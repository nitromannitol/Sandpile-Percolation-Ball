import SandpilePercolationBall.Sandpile.Torsion
import SandpilePercolationBall.Sandpile.OneStep
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Growth of strictly superharmonic functions

Let `w` be a real function on the sites with `-laplacian ω w ≥ η > 0` wherever `w > 0`, for
instance `w = u + (2 d + 1)⁻¹ s` built from the odometer `u` and the final heights `s` of a
sandpile, away from the source (`IsOdometer.inv_le_neg_laplacian`). Such a function grows
quadratically: from a site where `w = m > 0` one finds, within a distance of order `√m`, a site
where `w > 2 m`, and iterating this, a site where `w ≥ M` within a distance of order `√M`.

**Doubling step** (`exists_two_mul_lt_of_torsion_le`). Let `D` be a finite set of sites of the
infinite cluster with torsion function `τ_D` (`torsion ω D`), let `M` bound `τ_D`, and let `x`
be a site with `m = w x > 0`, `τ_D x > (2/3) M` and `M ≥ 3 m / (2 η)`. Then `w > 2 m` at some
site of `D` or at some open neighbour of a site of `D`. Otherwise `w ≤ 2 m` there; the function
`φ = 2 m - (3 m / (2 M)) τ_D` satisfies `φ ≥ m / 2`, `φ = 2 m` off `D`, and
`laplacian ω φ = -3 m / (2 M) ≥ -η` on `D`, so `w - φ` is subharmonic on `A = {y ∈ D | w y > 0}`
and nonpositive at the open neighbours of `A` outside `A`. By the maximum principle `w ≤ φ` on
`A`, while `φ x < m = w x`.

**Iteration** (`exists_le_apply_of_forall_exists_two_mul_lt`). If from every site `z` with
`0 < w z < M` one can reach a site where `w > 2 w z` within distance `R (w z)`, with `R`
monotone and nonnegative, then from `x₀` one reaches a site where `w ≥ M` within distance
`∑_{j < N} R (M / 2^j)`, as soon as `M ≤ 2^N w x₀`. Indeed the value at least doubles at each
step, so the `k`-th step from the end starts from a value below `M / 2^k`.

With the doubling step on the balls `clusterBall ω y (ρ m)` of the infinite cluster, of radius
`ρ m` depending on the current value `m`, each step moves by at most `ρ m + 1`. For
`ρ m = A √m + P` the total distance is at most `4 A √M + N (P + 1)`.

## Main definitions

* `clusterBall ω y r`: the sites of the infinite cluster at Euclidean distance less than `r`
  from `y`.

## Main results

* `OpenAdj.dist_toEuclidean`: open neighbours are at Euclidean distance one.
* `exists_two_mul_lt_of_torsion_le`: the doubling step.
* `exists_le_apply_of_forall_exists_two_mul_lt`: the abstract iteration.
* `exists_le_apply_of_torsion`, `exists_le_apply_of_torsion_sqrt`: the growth estimate for
  radii `ρ m` and `A √m + P`.
* `exists_le_two_pow_mul`: the number of doublings needed is at most `log₂ (M / η₀) + 1`.
* `exists_le_apply_of_torsion_logb`: from `w x₀ ≥ η₀`, a site where `w ≥ M` lies within
  distance `4 A √M + (log₂ (M / η₀) + 1) (P + 1)` of `x₀`.
* `IsOdometer.inv_le_of_pos`: `u + (2 d + 1)⁻¹ s` is at least `(2 d + 1)⁻¹` where positive.
* `IsOdometer.exists_le_apply_of_torsion`, `IsOdometer.exists_le_apply_of_torsion_sqrt`,
  `IsOdometer.exists_le_apply_of_torsion_logb`: the growth estimate for `u + (2 d + 1)⁻¹ s`,
  on balls avoiding the source.
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d}

/-! ### Euclidean distances on the lattice -/

section Distance

/-- Open neighbours are at Euclidean distance one. -/
theorem OpenAdj.dist_toEuclidean {x y : Site d} (h : OpenAdj ω x y) :
    dist (toEuclidean x) (toEuclidean y) = 1 := by
  have he : ∀ i : Fin d, ‖toEuclidean (unitVec i)‖ = 1 := fun i => by
    have : toEuclidean (unitVec i) = PiLp.single 2 i (1 : ℝ) := by
      ext j
      rw [toEuclidean_apply, PiLp.single_apply, unitVec, Pi.single_apply]
      split_ifs <;> simp
    rw [this, PiLp.norm_single, norm_one]
  obtain ⟨i, rfl | rfl⟩ := h.exists_eq_add_or_eq_sub
  · rw [dist_comm, dist_eq_norm, ← toEuclidean_sub, add_sub_cancel_left, he]
  · rw [dist_eq_norm, ← toEuclidean_sub, sub_sub_cancel, he]

/-- Only finitely many sites lie at Euclidean distance less than `r` from a site. -/
private theorem finite_setOf_dist_lt (y : Site d) (r : ℝ) :
    {x : Site d | dist (toEuclidean x) (toEuclidean y) < r}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge r
  refine (Set.Finite.pi (t := fun i => Set.Icc (y i - N) (y i + N))
    (fun i => Set.finite_Icc _ _)).subset ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro i
  have h1 := PiLp.dist_apply_le (toEuclidean x) (toEuclidean y) i
  have h2 : dist (toEuclidean x i) (toEuclidean y i) = |((x i - y i : ℤ) : ℝ)| := by
    simp [Real.dist_eq]
  have h3 : |((x i - y i : ℤ) : ℝ)| ≤ N := by
    have := hx.out
    linarith
  have h4 : |x i - y i| ≤ (N : ℤ) := by exact_mod_cast h3
  constructor <;> linarith [abs_le.1 h4]

/-- The sites of the infinite cluster at Euclidean distance less than `r` from `y`. -/
noncomputable def clusterBall (ω : Config d) (y : Site d) (r : ℝ) : Finset (Site d) :=
  ((finite_setOf_dist_lt y r).inter_of_right (infiniteCluster ω)).toFinset

/-- A site lies in `clusterBall ω y r` when it belongs to the infinite cluster and lies at
Euclidean distance less than `r` from `y`. -/
theorem mem_clusterBall {y z : Site d} {r : ℝ} :
    z ∈ clusterBall ω y r ↔ z ∈ infiniteCluster ω ∧ dist (toEuclidean z) (toEuclidean y) < r := by
  rw [clusterBall, Set.Finite.mem_toFinset]
  rfl

/-- The balls of the infinite cluster are sets of sites of the infinite cluster. -/
theorem coe_clusterBall_subset (y : Site d) (r : ℝ) :
    (clusterBall ω y r : Set (Site d)) ⊆ infiniteCluster ω :=
  fun _ hz => (mem_clusterBall.1 hz).1

end Distance

/-! ### The doubling step -/

section Doubling

variable {D : Finset (Site d)}

/-- **Doubling step.** Let `D` be a finite set of sites of the infinite cluster, and `w` a real
function with `η ≤ -laplacian ω w` at every site of `D` where `w > 0`, for some `η > 0`. Let `M`
bound the torsion function `τ_D` of `D`, and let `x` be a site with `w x > 0`,
`2 M < 3 τ_D x` and `3 w x ≤ 2 η M`. Then `w > 2 w x` at some site of `D` or at some open
neighbour of a site of `D`.

Otherwise, compare `w` with `φ = 2 m - (3 m / (2 M)) τ_D`, where `m = w x`, on the set
`A = {y ∈ D | w y > 0}` by the maximum principle: this gives `w x ≤ φ x < m`. -/
theorem exists_two_mul_lt_of_torsion_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {w : Site d → ℝ} {η M : ℝ} (hη : 0 < η) (hw : ∀ y ∈ D, 0 < w y → η ≤ -laplacian ω w y)
    {x : Site d} (hx : 0 < w x) (hτ : ∀ y, torsion ω D y ≤ M)
    (hτx : 2 * M < 3 * torsion ω D x) (hM : 3 * w x ≤ 2 * η * M) :
    ∃ y, (y ∈ D ∨ ∃ z ∈ D, OpenAdj ω z y) ∧ 2 * w x < w y := by
  have hM₀ : 0 < M := by
    by_contra h
    push Not at h
    have : 2 * η * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hxD : x ∈ D := by
    by_contra h
    rw [torsion_eq_zero_of_notMem h] at hτx
    linarith
  by_contra hcon
  push Not at hcon
  -- The comparison function `φ = 2 m - c τ_D` with `c = 3 m / (2 M)`.
  set m := w x
  set c : ℝ := 3 * m / (2 * M)
  have hcM : c * (2 * M) = 3 * m := div_mul_cancel₀ _ (by positivity)
  have hc₀ : 0 < c := by positivity
  have hcη : c ≤ η := by
    by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_right h (by positivity : (0 : ℝ) < 2 * M)
    linarith
  have hφ_lower : ∀ y, m / 2 ≤ 2 * m - c * torsion ω D y := fun y => by
    have := mul_le_mul_of_nonneg_left (hτ y) hc₀.le
    linarith
  have hLφ : ∀ y ∈ D, laplacian ω (fun z => 2 * m - c * torsion ω D z) y = -c := fun y hy => by
    rw [laplacian_sub_apply, laplacian_const, laplacian_const_mul_apply,
      laplacian_torsion hD hy, zero_sub, mul_one]
  -- The maximum principle on `A = {y ∈ D | w y > 0}`.
  have hAD : D.filter (fun y => 0 < w y) ⊆ D := Finset.filter_subset _ _
  have key := le_of_laplacian_nonpos ((Finset.coe_subset.2 hAD).trans hD)
    (f := fun y => w y - (2 * m - c * torsion ω D y)) (M := 0)
    (fun y hy => by
      obtain ⟨hyD, hwy⟩ := Finset.mem_filter.1 hy
      rw [laplacian_sub_apply, hLφ y hyD]
      linarith [hw y hyD hwy])
    (fun z hz y hzy hy => by
      by_cases hyD : y ∈ D
      · have : ¬0 < w y := fun h => hy (Finset.mem_filter.2 ⟨hyD, h⟩)
        linarith [hφ_lower y]
      · have := hcon y (Or.inr ⟨z, hAD hz, hzy⟩)
        rw [torsion_eq_zero_of_notMem hyD]
        linarith)
    (Finset.mem_filter.2 ⟨hxD, hx⟩)
  have := mul_lt_mul_of_pos_left hτx hc₀
  linarith

end Doubling

/-! ### Iteration -/

section Iteration

/-- **Iteration of the doubling step.** Let `R` be monotone and nonnegative. Suppose that from
every site `z` within distance `T` of `x₀` with `0 < w z < M` one reaches a site where
`w > 2 w z` within distance `R (w z)`. If `w x₀ > 0`, `M ≤ 2^N w x₀` and
`∑_{j < N} R (M / 2^j) ≤ T`, then `w ≥ M` at some site within distance `∑_{j < N} R (M / 2^j)`
of `x₀`.

The proof is by induction on `N`: a step is taken from `z` only if `2^N w z < M`, and then it
moves by at most `R (w z) ≤ R (M / 2^N)`. -/
theorem exists_le_apply_of_forall_exists_two_mul_lt {w : Site d → ℝ} {R : ℝ → ℝ}
    (hR : Monotone R) (hR₀ : ∀ m, 0 ≤ R m) {x₀ : Site d} {T M : ℝ}
    (hstep : ∀ z, dist (toEuclidean z) (toEuclidean x₀) ≤ T → 0 < w z → w z < M →
      ∃ z', 2 * w z < w z' ∧ dist (toEuclidean z') (toEuclidean z) ≤ R (w z))
    {N : ℕ} (hx₀ : 0 < w x₀) (hN : M ≤ 2 ^ N * w x₀) (hT : ∑ j ∈ range N, R (M / 2 ^ j) ≤ T) :
    ∃ y, M ≤ w y ∧ dist (toEuclidean y) (toEuclidean x₀) ≤ ∑ j ∈ range N, R (M / 2 ^ j) := by
  suffices H : ∀ N : ℕ, ∀ z, 0 < w z → M ≤ 2 ^ N * w z →
      dist (toEuclidean z) (toEuclidean x₀) + ∑ j ∈ range N, R (M / 2 ^ j) ≤ T →
      ∃ y, M ≤ w y ∧ dist (toEuclidean y) (toEuclidean z) ≤ ∑ j ∈ range N, R (M / 2 ^ j) from
    H N x₀ hx₀ hN (by rwa [dist_self, zero_add])
  intro N
  induction N with
  | zero =>
    intro z _ hz _
    exact ⟨z, by simpa using hz, by simp⟩
  | succ N ih =>
    intro z hz hMz hdz
    rw [Finset.sum_range_succ] at hdz ⊢
    have hS₀ : 0 ≤ ∑ j ∈ range N, R (M / 2 ^ j) := Finset.sum_nonneg fun j _ => hR₀ _
    have hRN := hR₀ (M / 2 ^ N)
    have hdist := dist_nonneg (x := toEuclidean z) (y := toEuclidean x₀)
    by_cases hdir : M ≤ 2 ^ N * w z
    · obtain ⟨y, hy, hyz⟩ := ih z hz hdir (by linarith)
      exact ⟨y, hy, by linarith⟩
    push Not at hdir
    have h2N : (0 : ℝ) < 2 ^ N := by positivity
    have hwz : w z < M / 2 ^ N := by
      rw [lt_div_iff₀ h2N]
      linarith
    have hwzM : w z < M := by
      have := le_mul_of_one_le_left hz.le (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := N))
      linarith
    obtain ⟨z', hz', hdz'⟩ := hstep z (by linarith) hz hwzM
    have hR' : R (w z) ≤ R (M / 2 ^ N) := hR hwz.le
    have hMz' : M ≤ 2 ^ N * w z' := by
      have := mul_le_mul_of_nonneg_left hz'.le h2N.le
      rw [pow_succ] at hMz
      linarith
    obtain ⟨y, hy, hyz'⟩ := ih z' (by linarith) hMz'
      (by linarith [dist_triangle (toEuclidean z') (toEuclidean z) (toEuclidean x₀)])
    exact ⟨y, hy, by linarith [dist_triangle (toEuclidean y) (toEuclidean z') (toEuclidean z)]⟩

/-- **Growth estimate.** Let `η > 0` and let `w` be a real function with `η ≤ -laplacian ω w`
wherever `w > 0` on the infinite cluster within distance `T + ρ M` of `x₀`, where `ρ` is
monotone and nonnegative. Suppose that for every site `y` within distance `T` of `x₀` with
`0 < w y < M`, the torsion function `τ` of the ball `clusterBall ω y (ρ (w y))` satisfies
`τ ≤ M'`, `2 M' < 3 τ y` and `3 w y ≤ 2 η M'` for some `M'`. If `w x₀ > 0`, `M ≤ 2^N w x₀` and
`∑_{j < N} (ρ (M / 2^j) + 1) ≤ T`, then `w ≥ M` at some site within distance
`∑_{j < N} (ρ (M / 2^j) + 1)` of `x₀`. -/
theorem exists_le_apply_of_torsion {w : Site d → ℝ} {η : ℝ} (hη : 0 < η) {ρ : ℝ → ℝ}
    (hρ : Monotone ρ) (hρ₀ : ∀ m, 0 ≤ ρ m) {x₀ : Site d} {T M : ℝ}
    (hw : ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x₀) < T + ρ M →
      0 < w y → η ≤ -laplacian ω w y)
    (hτ : ∀ y, dist (toEuclidean y) (toEuclidean x₀) ≤ T → 0 < w y → w y < M →
      ∃ M', (∀ z, torsion ω (clusterBall ω y (ρ (w y))) z ≤ M') ∧
        2 * M' < 3 * torsion ω (clusterBall ω y (ρ (w y))) y ∧ 3 * w y ≤ 2 * η * M')
    {N : ℕ} (hx₀ : 0 < w x₀) (hN : M ≤ 2 ^ N * w x₀)
    (hT : ∑ j ∈ range N, (ρ (M / 2 ^ j) + 1) ≤ T) :
    ∃ y, M ≤ w y ∧
      dist (toEuclidean y) (toEuclidean x₀) ≤ ∑ j ∈ range N, (ρ (M / 2 ^ j) + 1) := by
  refine exists_le_apply_of_forall_exists_two_mul_lt (R := fun m => ρ m + 1)
    (fun a b hab => by simpa using hρ hab) (fun m => by linarith [hρ₀ m]) ?_ hx₀ hN hT
  intro z hzT hz hzM
  obtain ⟨M', hτM, hτz, hMz⟩ := hτ z hzT hz hzM
  have hρz : ρ (w z) ≤ ρ M := hρ hzM.le
  have hwD : ∀ y ∈ clusterBall ω z (ρ (w z)), 0 < w y → η ≤ -laplacian ω w y := by
    intro y hy hwy
    obtain ⟨hyV, hyz⟩ := mem_clusterBall.1 hy
    refine hw y hyV ?_ hwy
    linarith [dist_triangle (toEuclidean y) (toEuclidean z) (toEuclidean x₀)]
  obtain ⟨y, hyD, hy⟩ :=
    exists_two_mul_lt_of_torsion_le (coe_clusterBall_subset z _) hη hwD hz hτM hτz hMz
  refine ⟨y, hy, ?_⟩
  rcases hyD with hyD | ⟨y₁, hy₁, hy₁y⟩
  · linarith [(mem_clusterBall.1 hyD).2]
  · have h₁ := (mem_clusterBall.1 hy₁).2
    have h₂ := hy₁y.dist_toEuclidean
    rw [dist_comm] at h₂
    linarith [dist_triangle (toEuclidean y) (toEuclidean y₁) (toEuclidean z)]

/-- The geometric bound `∑_{j < N} √(M / 2^j) ≤ 4 √M`. -/
theorem sum_sqrt_div_two_pow_le (M : ℝ) (N : ℕ) : ∑ j ∈ range N, √(M / 2 ^ j) ≤ 4 * √M := by
  set q : ℝ := √(1 / 2)
  have hpow : ∀ j : ℕ, √(M / 2 ^ j) = √M * q ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have : M / 2 ^ (j + 1) = M / 2 ^ j * (1 / 2) := by
        rw [pow_succ]
        ring
      rw [this, Real.sqrt_mul' _ (by norm_num), ih, pow_succ, mul_assoc]
  have hq₀ : 0 ≤ q := Real.sqrt_nonneg _
  have hq₁ : q ≤ 3 / 4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hgeom : ∑ j ∈ range N, q ^ j ≤ 4 := by
    rw [Finset.range_eq_Ico]
    refine (geom_sum_Ico_le_of_lt_one hq₀ (by linarith)).trans ?_
    rw [pow_zero, div_le_iff₀ (by linarith)]
    linarith
  simp only [hpow, ← Finset.mul_sum]
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg M)

/-- **Growth estimate, quantitative form.** The growth estimate `exists_le_apply_of_torsion`
for the radii `ρ m = A √m + P`, with `A, P ≥ 0`: if `w x₀ > 0`, `M ≤ 2^N w x₀` and
`4 A √M + N (P + 1) ≤ T`, then `w ≥ M` at some site within distance `4 A √M + N (P + 1)` of
`x₀`. -/
theorem exists_le_apply_of_torsion_sqrt {w : Site d → ℝ} {η : ℝ} (hη : 0 < η) {A P : ℝ}
    (hA : 0 ≤ A) (hP : 0 ≤ P) {x₀ : Site d} {T M : ℝ}
    (hw : ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x₀) < T + (A * √M + P) →
      0 < w y → η ≤ -laplacian ω w y)
    (hτ : ∀ y, dist (toEuclidean y) (toEuclidean x₀) ≤ T → 0 < w y → w y < M →
      ∃ M', (∀ z, torsion ω (clusterBall ω y (A * √(w y) + P)) z ≤ M') ∧
        2 * M' < 3 * torsion ω (clusterBall ω y (A * √(w y) + P)) y ∧ 3 * w y ≤ 2 * η * M')
    {N : ℕ} (hx₀ : 0 < w x₀) (hN : M ≤ 2 ^ N * w x₀) (hT : 4 * A * √M + N * (P + 1) ≤ T) :
    ∃ y, M ≤ w y ∧ dist (toEuclidean y) (toEuclidean x₀) ≤ 4 * A * √M + N * (P + 1) := by
  have hsum : ∑ j ∈ range N, (A * √(M / 2 ^ j) + P + 1) ≤ 4 * A * √M + N * (P + 1) := by
    have h := mul_le_mul_of_nonneg_left (sum_sqrt_div_two_pow_le M N) hA
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    linarith
  obtain ⟨y, hy, hyx⟩ := exists_le_apply_of_torsion (ρ := fun m => A * √m + P) hη
    (fun a b hab => by
      simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) hA)
    (fun m => by positivity) hw hτ hx₀ hN (hsum.trans hT)
  exact ⟨y, hy, hyx.trans hsum⟩

/-- The number of doublings needed to go from `η₀` to `M` is at most `log₂ (M / η₀) + 1`. -/
theorem exists_le_two_pow_mul {η₀ M : ℝ} (hη₀ : 0 < η₀) (hM : η₀ ≤ M) :
    ∃ N : ℕ, M ≤ 2 ^ N * η₀ ∧ (N : ℝ) ≤ Real.logb 2 (M / η₀) + 1 := by
  have h₁ : 1 ≤ M / η₀ := (one_le_div hη₀).2 hM
  have hl : 0 ≤ Real.logb 2 (M / η₀) := Real.logb_nonneg one_lt_two h₁
  refine ⟨⌈Real.logb 2 (M / η₀)⌉₊, ?_, (Nat.ceil_lt_add_one hl).le⟩
  have h₂ : M / η₀ ≤ 2 ^ ⌈Real.logb 2 (M / η₀)⌉₊ := by
    calc M / η₀ = (2 : ℝ) ^ Real.logb 2 (M / η₀) :=
          (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 (M / η₀)⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = 2 ^ ⌈Real.logb 2 (M / η₀)⌉₊ := Real.rpow_natCast _ _
  rwa [div_le_iff₀ hη₀] at h₂

/-- **Growth estimate with a logarithmic number of steps.** The estimate
`exists_le_apply_of_torsion_sqrt` when `w x₀ ≥ η₀ > 0` and `M ≥ η₀`: at most
`log₂ (M / η₀) + 1` doublings are needed, so `w ≥ M` at some site within distance
`4 A √M + (log₂ (M / η₀) + 1) (P + 1)` of `x₀`. -/
theorem exists_le_apply_of_torsion_logb {w : Site d → ℝ} {η : ℝ} (hη : 0 < η) {A P : ℝ}
    (hA : 0 ≤ A) (hP : 0 ≤ P) {x₀ : Site d} {T M η₀ : ℝ}
    (hw : ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x₀) < T + (A * √M + P) →
      0 < w y → η ≤ -laplacian ω w y)
    (hτ : ∀ y, dist (toEuclidean y) (toEuclidean x₀) ≤ T → 0 < w y → w y < M →
      ∃ M', (∀ z, torsion ω (clusterBall ω y (A * √(w y) + P)) z ≤ M') ∧
        2 * M' < 3 * torsion ω (clusterBall ω y (A * √(w y) + P)) y ∧ 3 * w y ≤ 2 * η * M')
    (hη₀ : 0 < η₀) (hx₀ : η₀ ≤ w x₀) (hM : η₀ ≤ M)
    (hT : 4 * A * √M + (Real.logb 2 (M / η₀) + 1) * (P + 1) ≤ T) :
    ∃ y, M ≤ w y ∧ dist (toEuclidean y) (toEuclidean x₀) ≤
      4 * A * √M + (Real.logb 2 (M / η₀) + 1) * (P + 1) := by
  obtain ⟨N, hN, hNl⟩ := exists_le_two_pow_mul hη₀ hM
  have hN' : M ≤ 2 ^ N * w x₀ := hN.trans (mul_le_mul_of_nonneg_left hx₀ (by positivity))
  have hb : 4 * A * √M + N * (P + 1) ≤ 4 * A * √M + (Real.logb 2 (M / η₀) + 1) * (P + 1) := by
    have := mul_le_mul_of_nonneg_right hNl (by linarith : (0 : ℝ) ≤ P + 1)
    linarith
  obtain ⟨y, hy, hyx⟩ :=
    exists_le_apply_of_torsion_sqrt hη hA hP hw hτ (hη₀.trans_le hx₀) hN' (hb.trans hT)
  exact ⟨y, hy, hyx.trans hb⟩

end Iteration

/-! ### Application to the odometer -/

section Odometer

variable {o : Site d} {n : ℕ} {u : Site d → ℕ}

/-- Let `w = u + (2 d + 1)⁻¹ s`, with `u` an odometer and `s` its final heights. Since `u` and
`s` are nonnegative integers, `w x > 0` forces `w x ≥ (2 d + 1)⁻¹`. -/
theorem IsOdometer.inv_le_of_pos (hu : IsOdometer ω o n u) {x : Site d}
    (hx : 0 < (u x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x) :
    (2 * d + 1 : ℝ)⁻¹ ≤ (u x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x := by
  have hs : (0 : ℝ) ≤ heights ω o n u x := by exact_mod_cast hu.heights_nonneg x
  have hc : (0 : ℝ) < (2 * d + 1 : ℝ)⁻¹ := by positivity
  rcases Nat.eq_zero_or_pos (u x) with h | h
  · rw [h, Nat.cast_zero, zero_add] at hx ⊢
    have h₁ : 0 < heights ω o n u x := by exact_mod_cast pos_of_mul_pos_right hx hc.le
    have h₂ : (1 : ℝ) ≤ heights ω o n u x := by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    exact le_mul_of_one_le_right hc.le h₂
  · have h₁ : (1 : ℝ) ≤ u x := by exact_mod_cast h
    have h₂ : (2 * d + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
    have h₃ := mul_nonneg hc.le hs
    linarith

/-- **Growth of the odometer.** Let `u` be the odometer of the sandpile started from `n` grains
at `o`, with final heights `s`, and `w = u + (2 d + 1)⁻¹ s`. The growth estimate
`exists_le_apply_of_torsion` holds for `w` with `η = (2 d + 1)⁻¹`, provided the source `o` lies
at distance at least `T + ρ M` from `x₀`, so that it avoids all the balls used. -/
theorem IsOdometer.exists_le_apply_of_torsion (hu : IsOdometer ω o n u) {ρ : ℝ → ℝ}
    (hρ : Monotone ρ) (hρ₀ : ∀ m, 0 ≤ ρ m) {x₀ : Site d} {T M : ℝ}
    (ho : T + ρ M ≤ dist (toEuclidean o) (toEuclidean x₀))
    (hτ : ∀ y, dist (toEuclidean y) (toEuclidean x₀) ≤ T →
      0 < (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y →
      (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y < M →
      ∃ M', (∀ z, torsion ω (clusterBall ω y
          (ρ ((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y))) z ≤ M') ∧
        2 * M' < 3 * torsion ω (clusterBall ω y
          (ρ ((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y))) y ∧
        3 * ((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) ≤ 2 * (2 * d + 1 : ℝ)⁻¹ * M')
    {N : ℕ} (hx₀ : 0 < (u x₀ : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x₀)
    (hN : M ≤ 2 ^ N * ((u x₀ : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x₀))
    (hT : ∑ j ∈ range N, (ρ (M / 2 ^ j) + 1) ≤ T) :
    ∃ y, M ≤ (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y ∧
      dist (toEuclidean y) (toEuclidean x₀) ≤ ∑ j ∈ range N, (ρ (M / 2 ^ j) + 1) :=
  SandpileBall.exists_le_apply_of_torsion (by positivity) hρ hρ₀
    (fun y _ hy hwy => hu.inv_le_neg_laplacian (by rintro rfl; linarith) hwy) hτ hx₀ hN hT

/-- **Growth of the odometer, quantitative form.** The estimate
`IsOdometer.exists_le_apply_of_torsion` for the radii `ρ m = A √m + P`, with `A, P ≥ 0`: if the
source `o` lies at distance at least `T + A √M + P` from `x₀`, `w x₀ > 0`, `M ≤ 2^N w x₀` and
`4 A √M + N (P + 1) ≤ T`, then `w ≥ M` at some site within distance `4 A √M + N (P + 1)` of
`x₀`. -/
theorem IsOdometer.exists_le_apply_of_torsion_sqrt (hu : IsOdometer ω o n u) {A P : ℝ}
    (hA : 0 ≤ A) (hP : 0 ≤ P) {x₀ : Site d} {T M : ℝ}
    (ho : T + (A * √M + P) ≤ dist (toEuclidean o) (toEuclidean x₀))
    (hτ : ∀ y, dist (toEuclidean y) (toEuclidean x₀) ≤ T →
      0 < (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y →
      (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y < M →
      ∃ M', (∀ z, torsion ω (clusterBall ω y
          (A * √((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) + P)) z ≤ M') ∧
        2 * M' < 3 * torsion ω (clusterBall ω y
          (A * √((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) + P)) y ∧
        3 * ((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) ≤ 2 * (2 * d + 1 : ℝ)⁻¹ * M')
    {N : ℕ} (hx₀ : 0 < (u x₀ : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x₀)
    (hN : M ≤ 2 ^ N * ((u x₀ : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x₀))
    (hT : 4 * A * √M + N * (P + 1) ≤ T) :
    ∃ y, M ≤ (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y ∧
      dist (toEuclidean y) (toEuclidean x₀) ≤ 4 * A * √M + N * (P + 1) :=
  SandpileBall.exists_le_apply_of_torsion_sqrt (by positivity) hA hP
    (fun y _ hy hwy => hu.inv_le_neg_laplacian (by rintro rfl; linarith) hwy) hτ hx₀ hN hT

/-- **Growth of the odometer, with a logarithmic number of steps.** Let
`w = u + (2 d + 1)⁻¹ s`. Under the hypotheses of `IsOdometer.exists_le_apply_of_torsion_sqrt`,
if `w x₀ > 0` and `M ≥ (2 d + 1)⁻¹`, then `w ≥ M` at some site within distance
`4 A √M + (log₂ ((2 d + 1) M) + 1) (P + 1)` of `x₀`, as soon as this distance is at most `T`.
The number of doublings is at most `log₂ ((2 d + 1) M) + 1` since `w x₀ ≥ (2 d + 1)⁻¹`. -/
theorem IsOdometer.exists_le_apply_of_torsion_logb (hu : IsOdometer ω o n u) {A P : ℝ}
    (hA : 0 ≤ A) (hP : 0 ≤ P) {x₀ : Site d} {T M : ℝ}
    (ho : T + (A * √M + P) ≤ dist (toEuclidean o) (toEuclidean x₀))
    (hτ : ∀ y, dist (toEuclidean y) (toEuclidean x₀) ≤ T →
      0 < (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y →
      (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y < M →
      ∃ M', (∀ z, torsion ω (clusterBall ω y
          (A * √((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) + P)) z ≤ M') ∧
        2 * M' < 3 * torsion ω (clusterBall ω y
          (A * √((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) + P)) y ∧
        3 * ((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) ≤ 2 * (2 * d + 1 : ℝ)⁻¹ * M')
    (hx₀ : 0 < (u x₀ : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x₀)
    (hM : (2 * d + 1 : ℝ)⁻¹ ≤ M)
    (hT : 4 * A * √M + (Real.logb 2 ((2 * d + 1) * M) + 1) * (P + 1) ≤ T) :
    ∃ y, M ≤ (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y ∧
      dist (toEuclidean y) (toEuclidean x₀) ≤
        4 * A * √M + (Real.logb 2 ((2 * d + 1) * M) + 1) * (P + 1) := by
  have hdiv : M / (2 * d + 1 : ℝ)⁻¹ = (2 * d + 1) * M := by rw [div_inv_eq_mul, mul_comm]
  rw [← hdiv] at hT ⊢
  exact SandpileBall.exists_le_apply_of_torsion_logb (by positivity) hA hP
    (fun y _ hy hwy => hu.inv_le_neg_laplacian (by rintro rfl; linarith) hwy) hτ
    (by positivity) (hu.inv_le_of_pos hx₀) hM hT

end Odometer

end SandpileBall
