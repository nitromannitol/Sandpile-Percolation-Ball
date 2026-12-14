import SandpilePercolationBall.Percolation.PatternTestLocal
import SandpilePercolationBall.Lattice.Animals

/-!
# Failure probability of the pattern tests

The pattern test `patternTest G c r R` at the cube of center `c` and size `R`, with inner size
`r`, asks that the pattern of the configuration in the cube admits a good completion in `G`.
The actual configuration is a completion of its own pattern. It is a good one when it lies in
`G` and every site of the inner cube labelled at size `R` is in its infinite cluster. Hence the
test fails with probability at most `ℙ_p(Gᶜ)` plus the probability that some site of the inner
cube has a finite open cluster reaching the boundary layer of the cube of size `R`, at
sup-distance at least `R - r` from the site. By the path criterion above the connectivity
threshold, such a site `x` has `T(x) ≥ R - r`, and the exponential tail of the threshold gives
the bound `(2r + 1)^d A exp(-(R - r) / A)` under the good-cube estimate. The same bound holds for
the disagreement of the labels at two sizes `R ≤ R'`.

Closing one bond multiplies probabilities by at most `1 / (1 - p)` (finite energy). Closing a
bond outside `bondsNear c R` does not change the test, so requiring the tests after every single
deletion costs at most the polynomial factor `1 + d (2R + 1)^d / (1 - p)`.

All the bounds hold for outer measures; no measurability of `G` is assumed.

## Main statements

* `measure_not_patternTest_le`: `ℙ_p(test fails) ≤ ℙ_p(Gᶜ) + ℙ_p(some labelled site of the
  inner cube is outside C∞)`.
* `exists_measure_localLabel_notMem_le`: the bound `(2r + 1)^d A exp(-(R - r) / A)` for the last
  event.
* `exists_measure_not_patternTest_le`, `exists_measure_not_labelsAgree_le`: the resulting bounds.
* `measure_not_patternTest_closeBond_le`, `measure_exists_not_patternTest_closeBond_le`,
  `measure_not_patternTestWithDeletions_le`: single deletions.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ} {p : unitInterval}

/-! ### Reduction to the good set and to finite clusters -/

/-- The pattern test fails only if the configuration is not good, or some site of the inner cube
labelled at size `R` is outside the infinite cluster. -/
theorem measure_not_patternTest_le (p : unitInterval) (G : Set (Config d)) (c : Site d)
    (r R : ℕ) :
    percolation d p {ω | ¬ patternTest G c r R ω} ≤
      percolation d p Gᶜ + percolation d p
        {ω | ∃ x ∈ latticeCube c r, localLabel ω c R x ∧ x ∉ infiniteCluster ω} := by
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases hG : ω ∈ G
  · refine Or.inr (by_contra fun h => hω (patternTest_of_mem hG fun x hx hl => ?_))
    exact by_contra fun hx' => h ⟨x, hx, hl, hx'⟩
  · exact Or.inl hG

/-- The labels at the sizes `R ≤ R'` disagree only if some site of the inner cube labelled at
size `R` is outside the infinite cluster. -/
theorem measure_not_labelsAgree_le (p : unitInterval) (c : Site d) (r : ℕ) {R R' : ℕ}
    (hR : R ≤ R') :
    percolation d p {ω | ¬ labelsAgree c r R R' ω} ≤ percolation d p
      {ω | ∃ x ∈ latticeCube c r, localLabel ω c R x ∧ x ∉ infiniteCluster ω} :=
  measure_mono fun _ hω => by_contra fun h => hω (labelsAgree_of_forall hR fun x hx hl =>
    by_contra fun hx' => h ⟨x, hx, hl, hx'⟩)

theorem measurableSet_labelsAgree (c : Site d) (r : ℕ) {R R' : ℕ} (hR : R ≤ R') :
    MeasurableSet {ω | labelsAgree c r R R' ω} :=
  measurableSet_of_local (finite_bondsNear_natCast c R') fun _ _ h =>
    (dependsOn_labelsAgree c r hR h).to_iff

/-! ### Finite clusters reaching far -/

/-- A site `x` of the cube of center `c` and size `r` with a finite open cluster, labelled at the
cube of size `R`, has connectivity threshold `T(x) ≥ R - r`, as soon as only finitely many cubes
of center `x` are not pre-good. -/
theorem le_connThreshold_of_localLabel {ω : Config d} {c x : Site d} {r R : ℕ}
    (hfin : ∀ᶠ N in atTop, IsPreGoodCube ω x N) (hx : x ∈ latticeCube c r)
    (hlab : localLabel ω c R x) (hxC : x ∉ infiniteCluster ω) :
    (R : ℝ) - r ≤ connThreshold ω x := by
  obtain ⟨w, hxw, i, hi⟩ := hlab
  by_contra hlt
  push Not at hlt
  refine hxC (mem_infiniteCluster_of_reachable_of_lt_abs hfin i.pos le_rfl
    (hxw.mono (openGraphIn_le_openGraph ω _)) ⟨i, ?_⟩)
  have h₁ := abs_sub_abs_le_abs_sub (w i - c i) (x i - c i)
  rw [sub_sub_sub_cancel_right] at h₁
  have h₂ := hx i
  have h₃ : (R : ℤ) - r ≤ |w i - x i| := by linarith
  have h₄ : (R : ℝ) - r ≤ |(w i : ℝ) - x i| := by exact_mod_cast h₃
  linarith

private lemma card_boxFinsetAt_eq_two_mul_add_one_pow (z : Site d) (r : ℕ) :
    #(boxFinsetAt z r) = (2 * r + 1) ^ d := by
  rw [boxFinsetAt, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun _ => 2 * r + 1) fun i _ => by rw [Int.card_Icc]; omega]
  simp

/-- **Finite clusters reaching far.** Under the good-cube estimate there is `A > 0`, depending on
`d` and `p` only, such that the probability that some site of the cube of center `c` and size `r`
is labelled at the cube of size `R` without being in the infinite cluster is at most
`(2r + 1)^d A exp(-(R - r) / A)`. -/
theorem exists_measure_localLabel_notMem_le (hp : GoodCubeEstimate d p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (c : Site d) (r R : ℕ),
      percolation d p {ω | ∃ x ∈ latticeCube c r, localLabel ω c R x ∧ x ∉ infiniteCluster ω} ≤
        ENNReal.ofReal ((2 * (r : ℝ) + 1) ^ d * (A * Real.exp (-((R : ℝ) - r) / A))) := by
  obtain ⟨A, hA, htail⟩ := exists_measureReal_le_connThreshold_le hp
  refine ⟨A, hA, fun c r R => ?_⟩
  set N₀ : Set (Config d) := {ω | ¬ ∀ z : Site d, ∀ᶠ N in atTop, IsPreGoodCube ω z N}
  have hN₀ : percolation d p N₀ = 0 := ae_iff.1 (ae_forall_eventually_isPreGoodCube hp)
  set E : Site d → Set (Config d) := fun x => {ω | (R : ℝ) - r ≤ connThreshold ω x}
  set a : ℝ := A * Real.exp (-((R : ℝ) - r) / A)
  have hsub : {ω | ∃ x ∈ latticeCube c r, localLabel ω c R x ∧ x ∉ infiniteCluster ω} ⊆
      N₀ ∪ ⋃ x ∈ boxFinsetAt c r, E x := by
    rintro ω ⟨x, hx, hlab, hxC⟩
    by_cases hω : ω ∈ N₀
    · exact Or.inl hω
    · have hgood : ∀ z : Site d, ∀ᶠ N in atTop, IsPreGoodCube ω z N := not_not.1 hω
      exact Or.inr (Set.mem_biUnion (mem_boxFinsetAt.2 hx)
        (le_connThreshold_of_localLabel (hgood x) hx hlab hxC))
  have hE : ∀ x, percolation d p (E x) ≤ ENNReal.ofReal a := fun x =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (htail x _)
  have hcard : ENNReal.ofReal ((2 * (r : ℝ) + 1) ^ d * a) =
      (#(boxFinsetAt c r) : ℝ≥0∞) * ENNReal.ofReal a := by
    rw [ENNReal.ofReal_mul (by positivity), card_boxFinsetAt_eq_two_mul_add_one_pow,
      show (2 * (r : ℝ) + 1) ^ d = (((2 * r + 1) ^ d : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
  calc percolation d p {ω | ∃ x ∈ latticeCube c r, localLabel ω c R x ∧ x ∉ infiniteCluster ω}
      ≤ percolation d p N₀ + percolation d p (⋃ x ∈ boxFinsetAt c r, E x) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ∑ x ∈ boxFinsetAt c r, percolation d p (E x) := by
        rw [hN₀, zero_add]
        exact measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ boxFinsetAt c r, ENNReal.ofReal a := sum_le_sum fun x _ => hE x
    _ = ENNReal.ofReal ((2 * (r : ℝ) + 1) ^ d * a) := by rw [sum_const, nsmul_eq_mul, hcard]

/-- **Failure probability of the pattern test.** Under the good-cube estimate there is `A > 0`,
depending on `d` and `p` only, such that for every set `G` of good configurations, every center
`c` and all sizes `r, R`, the pattern test fails with probability at most
`ℙ_p(Gᶜ) + (2r + 1)^d A exp(-(R - r) / A)`. -/
theorem exists_measure_not_patternTest_le (hp : GoodCubeEstimate d p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (G : Set (Config d)) (c : Site d) (r R : ℕ),
      percolation d p {ω | ¬ patternTest G c r R ω} ≤ percolation d p Gᶜ +
        ENNReal.ofReal ((2 * (r : ℝ) + 1) ^ d * (A * Real.exp (-((R : ℝ) - r) / A))) := by
  obtain ⟨A, hA, h⟩ := exists_measure_localLabel_notMem_le hp
  exact ⟨A, hA, fun G c r R =>
    (measure_not_patternTest_le p G c r R).trans (add_le_add le_rfl (h c r R))⟩

/-- **Failure probability of the agreement of labels.** Under the good-cube estimate there is
`A > 0`, depending on `d` and `p` only, such that the labels at sizes `R ≤ R'` disagree on the
cube of center `c` and size `r` with probability at most `(2r + 1)^d A exp(-(R - r) / A)`. -/
theorem exists_measure_not_labelsAgree_le (hp : GoodCubeEstimate d p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (c : Site d) (r R R' : ℕ), R ≤ R' →
      percolation d p {ω | ¬ labelsAgree c r R R' ω} ≤
        ENNReal.ofReal ((2 * (r : ℝ) + 1) ^ d * (A * Real.exp (-((R : ℝ) - r) / A))) := by
  obtain ⟨A, hA, h⟩ := exists_measure_localLabel_notMem_le hp
  exact ⟨A, hA, fun c r R R' hR => (measure_not_labelsAgree_le p c r hR).trans (h c r R)⟩

/-! ### Single deletions -/

/-- **Finite energy** for the pattern test after closing a bond. -/
theorem ofReal_mul_measure_not_patternTest_closeBond_le (p : unitInterval) (G : Set (Config d))
    (c : Site d) (r R : ℕ) (b : Bond d) :
    ENNReal.ofReal (1 - p) * percolation d p {ω | ¬ patternTest G c r R (closeBond b ω)} ≤
      percolation d p {ω | ¬ patternTest G c r R ω} :=
  ofReal_mul_measure_update_false_le p b {ω | ¬ patternTest G c r R ω}

/-- **Finite energy** for the pattern test after closing a bond: for `p < 1`, closing a bond
multiplies the failure probability by at most `1 / (1 - p)`. -/
theorem measure_not_patternTest_closeBond_le (hp₁ : (p : ℝ) < 1) (G : Set (Config d))
    (c : Site d) (r R : ℕ) (b : Bond d) :
    percolation d p {ω | ¬ patternTest G c r R (closeBond b ω)} ≤
      (ENNReal.ofReal (1 - p))⁻¹ * percolation d p {ω | ¬ patternTest G c r R ω} :=
  (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 (sub_pos.2 hp₁)).ne' ENNReal.ofReal_ne_top).1
    (ofReal_mul_measure_not_patternTest_closeBond_le p G c r R b)

/-- **Single deletions in a finite set.** For `p < 1`, the probability that the pattern test
fails after closing some bond of a finite set `F` is at most `|F| / (1 - p)` times the failure
probability of the test. -/
theorem measure_exists_not_patternTest_closeBond_le (hp₁ : (p : ℝ) < 1) (G : Set (Config d))
    (c : Site d) (r R : ℕ) (F : Finset (Bond d)) :
    percolation d p {ω | ∃ b ∈ F, ¬ patternTest G c r R (closeBond b ω)} ≤
      #F * (ENNReal.ofReal (1 - p))⁻¹ * percolation d p {ω | ¬ patternTest G c r R ω} := by
  have hU : {ω | ∃ b ∈ F, ¬ patternTest G c r R (closeBond b ω)} =
      ⋃ b ∈ F, {ω | ¬ patternTest G c r R (closeBond b ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [hU, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  exact (measure_biUnion_finset_le _ _).trans
    (sum_le_sum fun b _ => measure_not_patternTest_closeBond_le hp₁ G c r R b)

/-- The bonds of `bondsNear c N`, as a finite set. -/
def bondsNearFinset (c : Site d) (N : ℕ) : Finset (Bond d) := boxFinsetAt c N ×ˢ univ

theorem mem_bondsNearFinset {c : Site d} {N : ℕ} {b : Bond d} :
    b ∈ bondsNearFinset c N ↔ b ∈ bondsNear c N := by
  rw [bondsNearFinset, mem_product, mem_boxFinsetAt, mem_bondsNear_natCast_iff]
  simp only [mem_univ, and_true]
  rfl

theorem card_bondsNearFinset (c : Site d) (N : ℕ) :
    #(bondsNearFinset c N) = (2 * N + 1) ^ d * d := by
  rw [bondsNearFinset, card_product, card_boxFinsetAt_eq_two_mul_add_one_pow, card_univ,
    Fintype.card_fin]

/-- **Single deletions.** For `p < 1`, the probability that the pattern test fails, or fails
after closing some bond, is at most `1 + d (2R + 1)^d / (1 - p)` times the failure probability of
the test: closing a bond outside `bondsNear c R` does not change the test. -/
theorem measure_not_patternTestWithDeletions_le (hp₁ : (p : ℝ) < 1) (G : Set (Config d))
    (c : Site d) (r R : ℕ) :
    percolation d p {ω | ¬ patternTestWithDeletions G c r R ω} ≤
      (1 + ((2 * R + 1) ^ d * d : ℕ) * (ENNReal.ofReal (1 - p))⁻¹) *
        percolation d p {ω | ¬ patternTest G c r R ω} := by
  have hsub : {ω | ¬ patternTestWithDeletions G c r R ω} ⊆ {ω | ¬ patternTest G c r R ω} ∪
      {ω | ∃ b ∈ bondsNearFinset c R, ¬ patternTest G c r R (closeBond b ω)} := by
    intro ω hω
    simp only [patternTestWithDeletions, Set.mem_ofPred_eq, not_and_or, not_forall] at hω
    rcases hω with hω | ⟨b, hb⟩
    · exact Or.inl hω
    · by_cases hbR : b ∈ bondsNear c R
      · exact Or.inr ⟨b, mem_bondsNearFinset.2 hbR, hb⟩
      · exact Or.inl ((not_congr (patternTest_closeBond_iff_of_notMem hbR)).1 hb)
  calc percolation d p {ω | ¬ patternTestWithDeletions G c r R ω}
      ≤ percolation d p {ω | ¬ patternTest G c r R ω} + percolation d p
          {ω | ∃ b ∈ bondsNearFinset c R, ¬ patternTest G c r R (closeBond b ω)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ percolation d p {ω | ¬ patternTest G c r R ω} +
          #(bondsNearFinset c R) * (ENNReal.ofReal (1 - p))⁻¹ *
            percolation d p {ω | ¬ patternTest G c r R ω} :=
        add_le_add le_rfl (measure_exists_not_patternTest_closeBond_le hp₁ G c r R _)
    _ = _ := by rw [card_bondsNearFinset, add_mul, one_mul]

end SandpileBall
