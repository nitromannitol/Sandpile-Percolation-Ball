import SandpilePercolationBall.Sandpile.Growth
import SandpilePercolationBall.Percolation.Density
import SandpilePercolationBall.Percolation.ErgodicMaximal

/-!
# The nearest site of a cluster ball

Values of functions on the cluster ball `D_r(z) = V ∩ B_r(z)`, where `V = infiniteCluster ω`, are
read at an *anchor*: the site of `D_r(z)` nearest to the centre `z` in Euclidean distance, ties
being broken by the lexicographic order of the displacement `x - z`. The rule only depends on
`x - z`, so it commutes with translations: the anchor of the shifted configuration
`shiftConfig v ω` in the ball about `z` is the anchor of `ω` in the ball about `z + v`,
translated by `-v`. When the ball is empty there is no anchor, and the value read there is `0`.

The order is encoded by the key `nearestKey y = (∑ᵢ yᵢ², y)` of a displacement `y`, with values
in the lexicographic product `ℤ ×ₗ Lex (Fin d → ℤ)`. The key is injective, so a nonempty finite
set of sites has exactly one site of least key relative to `z`.

## Main definitions

* `nearestKey y`: the key `(|y|², y)` of a displacement, ordered lexicographically.
* `nearestIn z D`: the site of the finite set `D` of least key relative to `z`, or `none` if `D`
  is empty.
* `nearestSite ω z r = nearestIn z (clusterBall ω z r)`: the anchor of the cluster ball.
* `anchorValue ω z r f`: the value of `f` at the anchor, and `0` if the cluster ball is empty.

## Main statements

* `nearestSite_eq_some_iff`, `nearestSite_eq_none_iff`, `isSome_nearestSite_iff`:
  characterization of the anchor.
* `mem_clusterBall_of_nearestSite_eq_some`, `dist_le_of_nearestSite_eq_some`: the anchor lies in
  the cluster ball and is nearest to the centre.
* `exists_nearestSite_eq_some`: if the cluster ball contains a site at distance `s` from the
  centre, the anchor exists and lies at distance at most `s`.
* `nearestSite_eq_some_of_le`: enlarging the radius does not move an existing anchor.
* `clusterBall_shiftConfig`, `nearestSite_shiftConfig`, `nearestSite_eq_map_shiftConfig`,
  `anchorValue_shiftConfig`: translation covariance.
* `measurableSet_clusterBall_eq`, `measurableSet_nearestSite_eq`: the cluster ball and its anchor
  are measurable functions of the configuration.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### The key of a displacement -/

section Key

/-- The key of a displacement `y ∈ ℤ^d`: its squared Euclidean length, then `y` itself, ordered
lexicographically. -/
def nearestKey (y : Site d) : ℤ ×ₗ Lex (Site d) :=
  toLex (∑ i, y i ^ 2, toLex y)

theorem nearestKey_injective : Function.Injective (nearestKey (d := d)) := by
  intro y y' h
  simp only [nearestKey, toLex_inj, Prod.mk.injEq] at h
  exact h.2

/-- The squared Euclidean distance between two sites is the sum of the squares of the
coordinates of their difference. -/
theorem dist_toEuclidean_sq (x z : Site d) :
    dist (toEuclidean x) (toEuclidean z) ^ 2 = ((∑ i, (x - z) i ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  push_cast
  simp [Real.dist_eq, sq_abs]

variable {x y z : Site d}

/-- The key relative to `z` orders sites by their Euclidean distance to `z`. -/
theorem dist_le_of_nearestKey_le (h : nearestKey (x - z) ≤ nearestKey (y - z)) :
    dist (toEuclidean x) (toEuclidean z) ≤ dist (toEuclidean y) (toEuclidean z) := by
  have h1 : ∑ i, (x - z) i ^ 2 ≤ ∑ i, (y - z) i ^ 2 := by
    rcases Prod.Lex.toLex_le_toLex.1 h with h | h
    · exact h.le
    · exact h.1.le
  have h2 :
      dist (toEuclidean x) (toEuclidean z) ^ 2 ≤ dist (toEuclidean y) (toEuclidean z) ^ 2 := by
    rw [dist_toEuclidean_sq, dist_toEuclidean_sq]
    exact_mod_cast h1
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

/-- A site strictly nearer to `z` has a strictly smaller key relative to `z`. -/
theorem nearestKey_lt_of_dist_lt
    (h : dist (toEuclidean x) (toEuclidean z) < dist (toEuclidean y) (toEuclidean z)) :
    nearestKey (x - z) < nearestKey (y - z) := by
  refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
  have h2 : dist (toEuclidean x) (toEuclidean z) ^ 2 < dist (toEuclidean y) (toEuclidean z) ^ 2 :=
    pow_lt_pow_left₀ h dist_nonneg two_ne_zero
  rw [dist_toEuclidean_sq, dist_toEuclidean_sq] at h2
  exact_mod_cast h2

end Key

/-! ### The nearest site of a finite set -/

section NearestIn

/-- The site of the finite set `D` nearest to `z`, ties being broken by the lexicographic order
of the displacement `x - z`; `none` if `D` is empty. -/
noncomputable def nearestIn (z : Site d) (D : Finset (Site d)) : Option (Site d) :=
  if h : D.Nonempty then some (D.exists_min_image (fun x => nearestKey (x - z)) h).choose
  else none

variable {x z : Site d} {D : Finset (Site d)}

/-- The nearest site of `D` to `z` is the unique site of `D` of least key relative to `z`. -/
theorem nearestIn_eq_some_iff :
    nearestIn z D = some x ↔ x ∈ D ∧ ∀ y ∈ D, nearestKey (x - z) ≤ nearestKey (y - z) := by
  constructor
  · intro h
    by_cases hD : D.Nonempty
    · simp only [nearestIn, hD, ↓reduceDIte, Option.some.injEq] at h
      rw [← h]
      exact (D.exists_min_image _ hD).choose_spec
    · simp [nearestIn, hD] at h
  · rintro ⟨hx, hmin⟩
    have hD : D.Nonempty := ⟨x, hx⟩
    simp only [nearestIn, hD, ↓reduceDIte, Option.some.injEq]
    obtain ⟨hc, hcmin⟩ := (D.exists_min_image (fun x => nearestKey (x - z)) hD).choose_spec
    exact sub_left_injective (nearestKey_injective (le_antisymm (hcmin x hx) (hmin _ hc)))

theorem nearestIn_eq_none_iff : nearestIn z D = none ↔ D = ∅ := by
  by_cases hD : D.Nonempty
  · simp [nearestIn, hD, hD.ne_empty]
  · simp [nearestIn, Finset.not_nonempty_iff_eq_empty.1 hD]

theorem isSome_nearestIn_iff : (nearestIn z D).isSome ↔ D.Nonempty := by
  rw [← Option.ne_none_iff_isSome, Ne, nearestIn_eq_none_iff, ← Ne,
    Finset.nonempty_iff_ne_empty]

/-- The nearest site of the translate `D - v` to `z` is the nearest site of `D` to `z + v`,
translated by `-v`. -/
theorem nearestIn_map_subRight (z v : Site d) (D : Finset (Site d)) :
    nearestIn z (D.map (Equiv.subRight v).toEmbedding) = (nearestIn (z + v) D).map (· - v) := by
  cases h : nearestIn (z + v) D with
  | none =>
    rw [nearestIn_eq_none_iff] at h
    simp [h, nearestIn_eq_none_iff]
  | some x =>
    obtain ⟨hx, hmin⟩ := nearestIn_eq_some_iff.1 h
    rw [Option.map_some, nearestIn_eq_some_iff, Finset.mem_map_equiv, Equiv.subRight_symm_apply,
      sub_add_cancel]
    refine ⟨hx, fun y hy => ?_⟩
    rw [Finset.mem_map_equiv, Equiv.subRight_symm_apply] at hy
    have h1 : x - v - z = x - (z + v) := by abel
    have h2 : y + v - (z + v) = y - z := by abel
    simpa only [h1, h2] using hmin _ hy

end NearestIn

/-! ### The anchor of a cluster ball -/

section Anchor

variable {ω : Config d} {x y z : Site d} {r r' : ℝ}

/-- The anchor of the cluster ball `D_r(z) = clusterBall ω z r`: its site nearest to the centre
`z`, ties being broken by the lexicographic order of `x - z`; `none` if `D_r(z)` is empty. -/
noncomputable def nearestSite (ω : Config d) (z : Site d) (r : ℝ) : Option (Site d) :=
  nearestIn z (clusterBall ω z r)

theorem nearestSite_eq_some_iff :
    nearestSite ω z r = some x ↔
      x ∈ clusterBall ω z r ∧ ∀ y ∈ clusterBall ω z r, nearestKey (x - z) ≤ nearestKey (y - z) :=
  nearestIn_eq_some_iff

theorem nearestSite_eq_none_iff : nearestSite ω z r = none ↔ clusterBall ω z r = ∅ :=
  nearestIn_eq_none_iff

theorem isSome_nearestSite_iff : (nearestSite ω z r).isSome ↔ (clusterBall ω z r).Nonempty :=
  isSome_nearestIn_iff

/-- The anchor lies in the cluster ball. -/
theorem mem_clusterBall_of_nearestSite_eq_some (h : nearestSite ω z r = some x) :
    x ∈ clusterBall ω z r :=
  (nearestSite_eq_some_iff.1 h).1

/-- The anchor lies in the infinite cluster. -/
theorem mem_infiniteCluster_of_nearestSite_eq_some (h : nearestSite ω z r = some x) :
    x ∈ infiniteCluster ω :=
  (mem_clusterBall.1 (mem_clusterBall_of_nearestSite_eq_some h)).1

/-- The anchor lies at distance less than `r` from the centre. -/
theorem dist_lt_of_nearestSite_eq_some (h : nearestSite ω z r = some x) :
    dist (toEuclidean x) (toEuclidean z) < r :=
  (mem_clusterBall.1 (mem_clusterBall_of_nearestSite_eq_some h)).2

/-- **Minimality.** No site of the cluster ball is nearer to the centre than the anchor. -/
theorem dist_le_of_nearestSite_eq_some (h : nearestSite ω z r = some x)
    (hy : y ∈ clusterBall ω z r) :
    dist (toEuclidean x) (toEuclidean z) ≤ dist (toEuclidean y) (toEuclidean z) :=
  dist_le_of_nearestKey_le ((nearestSite_eq_some_iff.1 h).2 y hy)

/-- If the infinite cluster has a site `y` at distance less than `r` from `z`, the anchor of
`D_r(z)` exists and is at most as far from `z` as `y`. -/
theorem exists_nearestSite_eq_some (hy : y ∈ infiniteCluster ω)
    (hyr : dist (toEuclidean y) (toEuclidean z) < r) :
    ∃ x, nearestSite ω z r = some x ∧
      dist (toEuclidean x) (toEuclidean z) ≤ dist (toEuclidean y) (toEuclidean z) := by
  have hmem : y ∈ clusterBall ω z r := mem_clusterBall.2 ⟨hy, hyr⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (isSome_nearestSite_iff.2 ⟨y, hmem⟩)
  exact ⟨x, hx, dist_le_of_nearestSite_eq_some hx hmem⟩

/-- Enlarging the radius does not move an existing anchor. -/
theorem nearestSite_eq_some_of_le (h : nearestSite ω z r = some x) (hr : r ≤ r') :
    nearestSite ω z r' = some x := by
  obtain ⟨hx, hmin⟩ := nearestSite_eq_some_iff.1 h
  obtain ⟨hxV, hxr⟩ := mem_clusterBall.1 hx
  refine nearestSite_eq_some_iff.2 ⟨mem_clusterBall.2 ⟨hxV, hxr.trans_le hr⟩, fun y hy => ?_⟩
  obtain ⟨hyV, -⟩ := mem_clusterBall.1 hy
  by_cases hyr : dist (toEuclidean y) (toEuclidean z) < r
  · exact hmin y (mem_clusterBall.2 ⟨hyV, hyr⟩)
  · exact (nearestKey_lt_of_dist_lt (hxr.trans_le (not_lt.1 hyr))).le

/-! #### Translation covariance -/

/-- The cluster ball of the shifted configuration `shiftConfig v ω` about `z` is the cluster ball
of `ω` about `z + v`, translated by `-v`. -/
theorem clusterBall_shiftConfig (v z : Site d) (r : ℝ) (ω : Config d) :
    clusterBall (shiftConfig v ω) z r =
      (clusterBall ω (z + v) r).map (Equiv.subRight v).toEmbedding := by
  ext x
  rw [Finset.mem_map_equiv, Equiv.subRight_symm_apply, mem_clusterBall, mem_clusterBall,
    mem_infiniteCluster_shiftConfig, toEuclidean_add, toEuclidean_add, dist_add_right]

/-- **Translation covariance of the anchor.** The anchor of the shifted configuration
`shiftConfig v ω` in the ball about `z` is the anchor of `ω` in the ball about `z + v`,
translated by `-v`. -/
theorem nearestSite_shiftConfig (v z : Site d) (r : ℝ) (ω : Config d) :
    nearestSite (shiftConfig v ω) z r = (nearestSite ω (z + v) r).map (· - v) := by
  rw [nearestSite, nearestSite, clusterBall_shiftConfig, nearestIn_map_subRight]

/-- The anchor of the ball about `z` is the anchor of the ball about the origin for the
configuration seen from `z`, translated by `z`. -/
theorem nearestSite_eq_map_shiftConfig (ω : Config d) (z : Site d) (r : ℝ) :
    nearestSite ω z r = (nearestSite (shiftConfig z ω) 0 r).map (· + z) := by
  rw [nearestSite_shiftConfig, zero_add, Option.map_map]
  cases nearestSite ω z r <;> simp

/-- The value of `f` at the anchor of the cluster ball `D_r(z)`, and `0` if `D_r(z)` is
empty. -/
noncomputable def anchorValue (ω : Config d) (z : Site d) (r : ℝ) (f : Site d → ℝ) : ℝ :=
  (nearestSite ω z r).elim 0 f

theorem anchorValue_of_nearestSite_eq_some {f : Site d → ℝ} (h : nearestSite ω z r = some x) :
    anchorValue ω z r f = f x := by
  rw [anchorValue, h, Option.elim_some]

theorem anchorValue_of_clusterBall_eq_empty {f : Site d → ℝ} (h : clusterBall ω z r = ∅) :
    anchorValue ω z r f = 0 := by
  rw [anchorValue, nearestSite_eq_none_iff.2 h, Option.elim_none]

/-- Translation covariance of the value at the anchor. -/
theorem anchorValue_shiftConfig (v z : Site d) (r : ℝ) (ω : Config d) (f : Site d → ℝ) :
    anchorValue (shiftConfig v ω) z r f = anchorValue ω (z + v) r fun x => f (x - v) := by
  rw [anchorValue, anchorValue, nearestSite_shiftConfig]
  cases nearestSite ω (z + v) r <;> rfl

/-! #### Measurability -/

/-- The cluster ball `D_r(z)` lies in the cube `Q_N(z)` as soon as `r ≤ N`. -/
theorem clusterBall_subset_siteCubeAt (ω : Config d) (z : Site d) {r : ℝ} {N : ℕ}
    (hN : r ≤ N) : clusterBall ω z r ⊆ siteCubeAt z N := by
  intro x hx
  rw [mem_siteCubeAt]
  intro i
  have h1 := PiLp.dist_apply_le (toEuclidean x) (toEuclidean z) i
  have h2 : dist (toEuclidean x i) (toEuclidean z i) = |(x i : ℝ) - (z i : ℝ)| := by
    simp [Real.dist_eq]
  have h3 : ((|x i - z i| : ℤ) : ℝ) ≤ N := by
    push_cast
    linarith [(mem_clusterBall.1 hx).2]
  exact_mod_cast h3

/-- For a fixed finite set `A`, the event `{D_r(z) = A}` is measurable. -/
theorem measurableSet_clusterBall_eq (z : Site d) (r : ℝ) (A : Finset (Site d)) :
    MeasurableSet {ω : Config d | clusterBall ω z r = A} := by
  obtain ⟨N, hN⟩ := exists_nat_ge r
  by_cases hA : A ⊆ siteCubeAt z N
  · have h : {ω : Config d | clusterBall ω z r = A} =
        ⋂ x ∈ siteCubeAt z N, {ω | x ∈ clusterBall ω z r ↔ x ∈ A} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h x _ => by rw [h], fun h => Finset.ext fun x => ?_⟩
      by_cases hx : x ∈ siteCubeAt z N
      · exact h x hx
      · exact iff_of_false (fun h' => hx (clusterBall_subset_siteCubeAt ω z hN h'))
          (fun h' => hx (hA h'))
    rw [h]
    refine Finset.measurableSet_biInter _ fun x _ => ?_
    have hm : MeasurableSet {ω : Config d | x ∈ clusterBall ω z r} := by
      by_cases hxr : dist (toEuclidean x) (toEuclidean z) < r
      · simpa only [mem_clusterBall, hxr, and_true] using measurableSet_mem_infiniteCluster x
      · simp only [mem_clusterBall, hxr, and_false, Set.ofPred_false, MeasurableSet.empty]
    by_cases hxA : x ∈ A
    · simpa only [hxA, iff_true] using hm
    · simp only [hxA, iff_false]
      exact hm.compl
  · have h : {ω : Config d | clusterBall ω z r = A} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact hA (clusterBall_subset_siteCubeAt ω z hN)
    rw [h]
    exact MeasurableSet.empty

/-- The anchor is a measurable function of the configuration: each event
`{nearestSite ω z r = o}` is measurable. -/
theorem measurableSet_nearestSite_eq (z : Site d) (r : ℝ) (o : Option (Site d)) :
    MeasurableSet {ω : Config d | nearestSite ω z r = o} := by
  obtain ⟨N, hN⟩ := exists_nat_ge r
  classical
  have h : {ω : Config d | nearestSite ω z r = o} =
      ⋃ A ∈ (siteCubeAt z N).powerset.filter (fun A => nearestIn z A = o),
        {ω | clusterBall ω z r = A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      exists_prop]
    refine ⟨fun h => ⟨_, ⟨clusterBall_subset_siteCubeAt ω z hN, h⟩, rfl⟩, ?_⟩
    rintro ⟨A, ⟨-, hA⟩, h⟩
    rw [nearestSite, h]
    exact hA
  rw [h]
  exact Finset.measurableSet_biUnion _ fun A _ => measurableSet_clusterBall_eq z r A

end Anchor

end SandpileBall
