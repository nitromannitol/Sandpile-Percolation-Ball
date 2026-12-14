import SandpilePercolationBall.Percolation.ErgodicMaximal
import SandpilePercolationBall.Percolation.DensityThresholdRiemann

/-!
# Lattice points in a thin shell

For `ρ, ε > 0` there is `δ ∈ (0, ρ)` such that, for all large `R`, at most `ε R^d` lattice points
`z` satisfy `R (ρ - 2δ) < |z - R X₀| ≤ R ρ`.

Each lattice point `z` carries the unit box `z + [-1/2, 1/2)^d`; distinct points carry disjoint
boxes, and every point of such a box lies within `d` of `z`. Hence the boxes of the points of the
shell lie in the annulus `B̄(R X₀, R ρ + d) \ B̄(R X₀, R (ρ - 2δ) - d)`, whose volume is at most
`ω_d d (R ρ + d)^{d-1} (2 δ R + 2 d)`, with `ω_d` the volume of the unit ball.
-/

open MeasureTheory Filter Metric

namespace SandpileBall

variable {d : ℕ}

/-- The number of lattice points `z` with `r < |z - c| ≤ s` is at most the volume of the annulus
`B̄(c, s + d) \ B̄(c, r - d)`: the unit boxes `z + [-1/2, 1/2)^d` are disjoint and contained in
it. -/
private lemma card_le_volume_annulus (T : Finset (Site d)) (c : Space d) (r s : ℝ) (hrs : r ≤ s)
    (hT : ∀ z ∈ T, r < dist (toEuclidean z) c ∧ dist (toEuclidean z) c ≤ s) :
    (T.card : ℝ) ≤ volume.real (closedBall c (s + d)) - volume.real (closedBall c (r - d)) := by
  let U : Site d → Set (Space d) := fun z => WithLp.ofLp ⁻¹' triadicBox 0 z
  have hUm : ∀ z, MeasurableSet (U z) := fun z =>
    (measurableSet_triadicBox 0 z).preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable
  have hUvol' : ∀ z, volume (U z) = 1 := fun z => by
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (measurableSet_triadicBox 0 z).nullMeasurableSet, volume_triadicBox]
    simp
  have hUvol : ∀ z, volume.real (U z) = 1 := fun z => by
    rw [measureReal_def, hUvol']; simp
  have hdisj : (T : Set (Site d)).PairwiseDisjoint U := fun z _ z' _ hzz' =>
    (disjoint_triadicBox hzz').preimage WithLp.ofLp
  have hsub : (⋃ z ∈ T, U z) ⊆ closedBall c (s + d) \ closedBall c (r - d) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    obtain ⟨h₁, h₂⟩ := hT z hz
    have hbox : ‖y - toEuclidean z‖ ≤ d := by
      have h := norm_toLp_le_of_forall_abs_le (v := fun i => y i - (z i : ℝ)) (a := 1)
        zero_le_one fun i => by
          have hi := hyz i (Set.mem_univ i)
          simp only [pow_zero, one_mul, Set.mem_Ico] at hi
          rw [abs_le]
          constructor <;> linarith [hi.1, hi.2]
      have e : y - toEuclidean z = WithLp.toLp 2 (fun i => y i - (z i : ℝ)) := by
        ext i; simp [toEuclidean]
      rw [e]; simpa using h
    have hd' : dist y (toEuclidean z) ≤ d := by rwa [dist_eq_norm]
    have h₃ := dist_triangle y (toEuclidean z) c
    have h₄ := dist_triangle (toEuclidean z) y c
    rw [dist_comm (toEuclidean z) y] at h₄
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall]; linarith
    · rw [mem_closedBall, not_le]; linarith
  have hsub' : closedBall c (r - d) ⊆ closedBall c (s + d) :=
    closedBall_subset_closedBall (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hsum := measureReal_biUnion_finset (μ := volume) hdisj (fun z _ => hUm z)
    (fun z _ => by rw [hUvol']; exact ENNReal.one_ne_top)
  rw [Finset.sum_congr rfl fun z _ => hUvol z, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [← measureReal_sdiff hsub' measurableSet_closedBall measure_closedBall_lt_top.ne]
  exact hsum.symm.le.trans (measureReal_mono hsub
    (measure_ne_top_of_subset Set.sdiff_subset measure_closedBall_lt_top.ne))

/-- The volume of a closed ball of `ℝ^d` (`d ≥ 1`) of any real radius `r`: it is
`max r 0 ^ d` times the volume of the unit ball. -/
private lemma measureReal_closedBall_eq_max (hd : 1 ≤ d) (c : Space d) (r : ℝ) :
    volume.real (closedBall c r) = max r 0 ^ d * volume.real (ball (0 : Space d) 1) := by
  rcases le_or_gt 0 r with h | h
  · rw [measureReal_closedBall c h, max_eq_left h]
  · rw [closedBall_eq_empty.2 h, measureReal_empty, max_eq_right h.le,
      zero_pow (by omega), zero_mul]

/-- The volume of the annulus `B̄(c, R ρ + d) \ B̄(c, R (ρ - 2δ) - d)` is at most
`3 d ω_d (ρ + d)^{d-1} δ R^d` once `R ≥ 1` and `2 d ≤ δ R`. -/
private lemma volume_annulus_le (hd : 1 ≤ d) (c : Space d) {R ρ δ : ℝ} (hR : 1 ≤ R) (hρ : 0 < ρ)
    (hδ : 0 ≤ δ) (hδR : 2 * d ≤ δ * R) :
    volume.real (closedBall c (R * ρ + d)) - volume.real (closedBall c (R * (ρ - 2 * δ) - d)) ≤
      3 * d * (ρ + d) ^ (d - 1) * volume.real (ball (0 : Space d) 1) * δ * R ^ d := by
  have hω : 0 ≤ volume.real (ball (0 : Space d) 1) := measureReal_nonneg
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hR0 : 0 ≤ R := by linarith
  have hb0 : 0 ≤ R * ρ + d := by positivity
  rw [measureReal_closedBall_eq_max hd, measureReal_closedBall_eq_max hd, max_eq_left hb0,
    ← sub_mul]
  refine (mul_le_mul_of_nonneg_right
    (?_ : _ ≤ 3 * d * (ρ + d) ^ (d - 1) * δ * R ^ d) hω).trans_eq (by ring)
  · set b := R * ρ + d with hb
    set a := max (R * (ρ - 2 * δ) - d) 0 with ha
    have ha0 : 0 ≤ a := le_max_right _ _
    have hδR' : 0 ≤ δ * R := by positivity
    have hab : a ≤ b := max_le (by nlinarith) hb0
    have hba : b - a ≤ 3 * δ * R := by
      have : R * ρ + d - (R * (ρ - 2 * δ) - d) ≤ 3 * δ * R := by nlinarith
      linarith [le_max_left (R * (ρ - 2 * δ) - d) 0]
    have h := abs_pow_sub_pow_le b a d
    rw [abs_of_nonneg (sub_nonneg.2 hab), abs_of_nonneg hb0, abs_of_nonneg ha0,
      max_eq_left hab] at h
    have hbK : b ≤ R * (ρ + d) := by nlinarith [mul_le_mul_of_nonneg_right hR hd0]
    have hpow : b ^ (d - 1) ≤ R ^ (d - 1) * (ρ + d) ^ (d - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hb0 hbK _
    refine (le_abs_self _).trans (h.trans ?_)
    calc (b - a) * d * b ^ (d - 1) ≤ (3 * δ * R) * d * (R ^ (d - 1) * (ρ + d) ^ (d - 1)) := by
          gcongr
      _ = 3 * d * (ρ + d) ^ (d - 1) * δ * (R * R ^ (d - 1)) := by ring
      _ = 3 * d * (ρ + d) ^ (d - 1) * δ * R ^ d := by
          rw [← pow_succ' R (d - 1), Nat.sub_add_cancel hd]

open Classical in
/-- **Lattice points in a thin shell.** For `ρ, ε > 0` there is `δ ∈ (0, ρ)` such that, for all
large `R`, at most `ε R^d` sites `z` of the cube `Q_{⌈c R⌉}(0)` satisfy
`R (ρ - 2δ) < |z - R X₀| ≤ R ρ`. -/
theorem exists_card_shell_le (hd : 1 ≤ d) (X₀ : Space d) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ᶠ R : ℝ in atTop,
      (((siteCubeAt 0 ⌈c * R⌉₊).filter fun z : Site d =>
        R * (ρ - 2 * δ) < dist (toEuclidean z) (R • X₀) ∧
          dist (toEuclidean z) (R • X₀) ≤ R * ρ).card : ℝ) ≤ ε * R ^ d := by
  have hω0 : 0 ≤ volume.real (ball (0 : Space d) 1) := measureReal_nonneg
  set M : ℝ := 3 * d * (ρ + d) ^ (d - 1) * volume.real (ball (0 : Space d) 1) with hM
  have hM0 : 0 ≤ M := by positivity
  have hδ0 : 0 < min (ρ / 2) (ε / (M + 1)) := lt_min (by positivity) (by positivity)
  refine ⟨min (ρ / 2) (ε / (M + 1)), hδ0, (min_le_left _ _).trans_lt (by linarith), ?_⟩
  set δ := min (ρ / 2) (ε / (M + 1)) with hδ
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * d / δ)] with R hR hR'
  have hδR : 2 * d ≤ δ * R := by
    rw [div_le_iff₀ hδ0] at hR'
    linarith
  have hRδ : 0 ≤ R * δ := mul_nonneg (zero_le_one.trans hR) hδ0.le
  have hcard := card_le_volume_annulus
    ((siteCubeAt 0 ⌈c * R⌉₊).filter fun z : Site d =>
      R * (ρ - 2 * δ) < dist (toEuclidean z) (R • X₀) ∧ dist (toEuclidean z) (R • X₀) ≤ R * ρ)
    (R • X₀) (R * (ρ - 2 * δ)) (R * ρ) (by linarith) fun z hz => (Finset.mem_filter.1 hz).2
  refine hcard.trans ((volume_annulus_le hd _ hR hρ hδ0.le hδR).trans ?_)
  have hMδ : M * δ ≤ ε := by
    calc M * δ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM0
      _ ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
  calc 3 * d * (ρ + d) ^ (d - 1) * volume.real (ball (0 : Space d) 1) * δ * R ^ d
      = (M * δ) * R ^ d := by rw [hM]
    _ ≤ ε * R ^ d := mul_le_mul_of_nonneg_right hMδ (by positivity)

end SandpileBall
