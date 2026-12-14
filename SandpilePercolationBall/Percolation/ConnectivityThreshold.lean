import SandpilePercolationBall.Percolation.Connectivity
import SandpilePercolationBall.Green.Threshold

/-!
# The connectivity threshold

This is input (i) of Section 2 of the manuscript. The *connectivity threshold* `T(z)` at a center
`z` is one more than the largest size `N` such that the cube `Q_N(z)` of center `z` and size `N`
is not pre-good (`connThreshold`). If only finitely many cubes of center `z` fail to be
pre-good, which holds almost surely for all `z` at once (`ae_forall_eventually_isPreGoodCube`),
then all cubes `Q_N(z)` with `N ≥ T(z)` are pre-good, and the deterministic statements of
`Percolation/Connectivity.lean` give, for every scale `s ≥ T(z)`:

* (a) two sites of `C∞` at Euclidean distance at most `s` from `z` are joined by an open path in
  the closed Euclidean ball of radius `3 √d s` about `z` (in the cube `Q_{⌈2s⌉}(z)`);
* (b) if an open path from `z` reaches a site `u` with `|u - z|_∞ > s`, then `z ∈ C∞`;
* (c) if `z ∉ C∞`, its open cluster lies in the cube `Q_{T(z)}(z)`, and even in the Euclidean
  ball of radius `T(z) / 10` about `z`.

The threshold has an exponential tail, uniformly in `z`: if `T(z) ≥ t > 1` then some cube
`Q_N(z)` with `N ≥ t - 1` is not pre-good, and the union bound with the estimate of Dario and
Gu gives `ℙ(T(z) ≥ t) ≤ A exp(-t / A)`, with `A` depending on `d, p` only. Hence the thresholds
are at most `(log l)^2` in the boxes `|z|_∞ ≤ l^{C₀}` for `l` large, almost surely. The
threshold is covariant under the shifts: `T_{shiftConfig v ω}(z) = T_ω(z + v)`.

## Main statements

* `isPreGoodCube_of_connThreshold_le`: cubes above the threshold are pre-good.
* `reachable_of_dist_le_of_connThreshold_le`, `mem_infiniteCluster_of_reachable_of_lt_abs`,
  `cluster_subset_latticeCube_connThreshold`, `dist_lt_of_mem_cluster_of_connThreshold`:
  (a), (b), (c) above.
* `exists_measureReal_le_connThreshold_le`: the exponential tail.
* `connThreshold_shiftConfig`: translation covariance.
* `ae_connThreshold_le_log_sq`: polylogarithmic thresholds in polynomial boxes.
* `ae_connectivity`: all of the above at once, almost surely.
-/

open MeasureTheory ProbabilityTheory Filter

namespace SandpileBall

variable {d : ℕ} {ω : Config d} {z : Site d}

/-! ### The threshold -/

/-- The connectivity threshold at `z`: one more than the largest size `N` such that the cube of
center `z` and size `N` is not pre-good. It is `1` if every cube of center `z` is pre-good, and,
by convention, also if infinitely many of them are not (an event of probability zero). -/
noncomputable def connThreshold (ω : Config d) (z : Site d) : ℕ :=
  sSup {N | ¬ IsPreGoodCube ω z N} + 1

lemma one_le_connThreshold (ω : Config d) (z : Site d) : 1 ≤ connThreshold ω z :=
  Nat.le_add_left 1 _

/-- If only finitely many cubes of center `z` are not pre-good, every cube of center `z` and size
at least the threshold is pre-good. -/
lemma isPreGoodCube_of_connThreshold_le (hfin : ∀ᶠ N in atTop, IsPreGoodCube ω z N) {N : ℕ}
    (hN : connThreshold ω z ≤ N) : IsPreGoodCube ω z N := by
  by_contra h
  have hbdd : BddAbove {N | ¬ IsPreGoodCube ω z N} := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hfin
    exact ⟨N₀, fun N' hN' => by
      by_contra h'
      exact hN' (hN₀ N' (not_le.1 h').le)⟩
  have := le_csSup hbdd h
  unfold connThreshold at hN
  omega

lemma forall_isPreGoodCube_of_connThreshold_le (hfin : ∀ᶠ N in atTop, IsPreGoodCube ω z N)
    {N : ℕ} (hN : connThreshold ω z ≤ N) : ∀ N' ≥ N, IsPreGoodCube ω z N' :=
  fun _ hN' => isPreGoodCube_of_connThreshold_le hfin (hN.trans hN')

/-- A threshold at least `t > 1` comes from a cube of size `N ≥ t - 1` that is not pre-good. -/
lemma exists_not_isPreGoodCube_of_le_connThreshold {t : ℝ} (ht : 1 < t)
    (h : t ≤ (connThreshold ω z : ℝ)) : ∃ N : ℕ, ¬ IsPreGoodCube ω z N ∧ t ≤ N + 1 := by
  set S := {N | ¬ IsPreGoodCube ω z N} with hS
  have hT : (connThreshold ω z : ℝ) = (sSup S : ℕ) + 1 := by
    rw [connThreshold, ← hS]
    push_cast
    rfl
  by_cases hbdd : BddAbove S
  · have hne : S.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hT, hem, csSup_empty] at h
      norm_num at h
      linarith
    exact ⟨sSup S, Nat.sSup_mem hne hbdd, hT ▸ h⟩
  · rw [not_bddAbove_iff] at hbdd
    obtain ⟨N, hN, hlt⟩ := hbdd ⌈t⌉₊
    refine ⟨N, hN, ?_⟩
    have h₁ := Nat.le_ceil t
    have h₂ : (⌈t⌉₊ : ℝ) < N := by exact_mod_cast hlt
    linarith

/-! ### Consequences above the threshold -/

section Deterministic

variable (hfin : ∀ᶠ N in atTop, IsPreGoodCube ω z N)
include hfin

/-- **Connectivity above the threshold**, in cubes. If only finitely many cubes of center `z`
are not pre-good and `T(z) ≤ 2N`, two sites of the infinite cluster in the cube of center `z` and
size `N` are joined by an open path in the cube of size `2N`. -/
theorem reachable_two_mul_of_connThreshold_le {N : ℕ} (hN : connThreshold ω z ≤ 2 * N)
    {x y : Site d} (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω)
    (hxQ : x ∈ latticeCube z N) (hyQ : y ∈ latticeCube z N) :
    (openGraphIn ω (latticeCube z (2 * N))).Reachable x y :=
  reachable_two_mul_of_mem_infiniteCluster (isPreGoodCube_of_connThreshold_le hfin hN) hx hy
    hxQ hyQ

/-- **Connectivity above the threshold**, in Euclidean balls. If only finitely many cubes of
center `z` are not pre-good and `T(z) ≤ s`, two sites of the infinite cluster at Euclidean
distance at most `s` from `z` are joined by an open path in the closed Euclidean ball of radius
`3 √d s` about `z`. -/
theorem reachable_of_dist_le_of_connThreshold_le {s : ℝ} (hs : (connThreshold ω z : ℝ) ≤ s)
    {x y : Site d} (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω)
    (hxs : dist (toEuclidean x) (toEuclidean z) ≤ s)
    (hys : dist (toEuclidean y) (toEuclidean z) ≤ s) :
    (openGraphIn ω {w | dist (toEuclidean w) (toEuclidean z) ≤ 3 * Real.sqrt d * s}).Reachable
      x y := by
  have hs₁ : 1 ≤ s := le_trans (by exact_mod_cast one_le_connThreshold ω z) hs
  set N := ⌈2 * s⌉₊ with hNdef
  have hN₁ : 2 * s ≤ N := Nat.le_ceil _
  have hN₂ : (N : ℝ) < 2 * s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hthr : connThreshold ω z ≤ N := by
    have : (connThreshold ω z : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have inner : ∀ w, dist (toEuclidean w) (toEuclidean z) ≤ s →
      ∀ k, 10 * |w k - z k| ≤ 9 * (N : ℤ) := by
    intro w hw k
    have h₁ := abs_sub_apply_le_dist w z k
    have h₂ : ((10 * |w k - z k| : ℤ) : ℝ) ≤ ((9 * N : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h₂
  refine (reachable_of_mem_infiniteCluster_of_isPreGoodCube
    (isPreGoodCube_of_connThreshold_le hfin hthr) hx hy (inner x hxs) (inner y hys)).mono
    (openGraphIn_mono ω fun w hw => ?_)
  have h₁ := dist_toEuclidean_le_of_mem_latticeCube hw
  have h₂ : Real.sqrt d * N ≤ Real.sqrt d * (3 * s) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  change dist (toEuclidean w) (toEuclidean z) ≤ 3 * Real.sqrt d * s
  linarith

/-- **Path criterion above the threshold.** In dimension `d ≥ 1`, if only finitely many cubes of
center `z` are not pre-good and `T(z) ≤ N`, a site `x` with `10 |x - z|_∞ ≤ 9N` joined by an
open path to a site outside the cube of center `z` and size `N` is in the infinite cluster. -/
theorem mem_infiniteCluster_of_reachable_notMem_of_connThreshold_le (hd : 1 ≤ d) {N : ℕ}
    (hN : connThreshold ω z ≤ N) {x u : Site d} (hxz : ∀ k, 10 * |x k - z k| ≤ 9 * N)
    (hu : u ∉ latticeCube z N) (hxu : (openGraph ω).Reachable x u) : x ∈ infiniteCluster ω :=
  mem_infiniteCluster_of_reachable_notMem hd ((one_le_connThreshold ω z).trans hN)
    (forall_isPreGoodCube_of_connThreshold_le hfin hN) hxz hu hxu

/-- **Path criterion above the threshold.** In dimension `d ≥ 1`, if only finitely many cubes of
center `z` are not pre-good and `T(z) ≤ s`, an open path from `z` to a site `u` with
`|u - z|_∞ > s` implies `z ∈ C∞`. -/
theorem mem_infiniteCluster_of_reachable_of_lt_abs (hd : 1 ≤ d) {s : ℝ}
    (hs : (connThreshold ω z : ℝ) ≤ s) {u : Site d} (hzu : (openGraph ω).Reachable z u)
    (hu : ∃ k, s < |(u k : ℝ) - z k|) : z ∈ infiniteCluster ω := by
  have hthr : connThreshold ω z ≤ ⌊s⌋₊ := Nat.le_floor hs
  have hs₀ : 0 ≤ s := le_trans (by positivity) hs
  refine mem_infiniteCluster_of_reachable_notMem_of_connThreshold_le hfin hd hthr
    (fun k => by rw [sub_self, abs_zero, mul_zero]; positivity) (fun hQ => ?_) hzu
  obtain ⟨k, hk⟩ := hu
  have h₁ : ((|u k - z k| : ℤ) : ℝ) ≤ ((⌊s⌋₊ : ℤ) : ℝ) := by exact_mod_cast hQ k
  have h₂ : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs₀
  push_cast at h₁
  linarith

/-- **Path criterion above the threshold**, Euclidean form. In dimension `d ≥ 1`, if only
finitely many cubes of center `z` are not pre-good, an open path from `z` to a site at Euclidean
distance more than `√d T(z)` from `z` implies `z ∈ C∞`. -/
theorem mem_infiniteCluster_of_reachable_of_lt_dist (hd : 1 ≤ d) {u : Site d}
    (hzu : (openGraph ω).Reachable z u)
    (hu : Real.sqrt d * connThreshold ω z < dist (toEuclidean u) (toEuclidean z)) :
    z ∈ infiniteCluster ω :=
  mem_infiniteCluster_of_reachable_notMem_of_connThreshold_le hfin hd le_rfl
    (fun k => by rw [sub_self, abs_zero, mul_zero]; positivity)
    (notMem_latticeCube_of_lt_dist hu) hzu

/-- **Radius of a finite cluster.** In dimension `d ≥ 1`, if only finitely many cubes of center
`z` are not pre-good and `z ∉ C∞`, the open cluster of `z` lies in the cube of center `z` and
size `T(z)`. -/
theorem cluster_subset_latticeCube_connThreshold (hd : 1 ≤ d) (hz : z ∉ infiniteCluster ω) :
    cluster ω z ⊆ latticeCube z (connThreshold ω z) :=
  cluster_subset_latticeCube hd (one_le_connThreshold ω z)
    (forall_isPreGoodCube_of_connThreshold_le hfin le_rfl)
    (fun k => by rw [sub_self, abs_zero, mul_zero]; positivity) hz

/-- **Radius of a finite cluster**, Euclidean form. In dimension `d ≥ 1`, if only finitely many
cubes of center `z` are not pre-good and `z ∉ C∞`, every site of the open cluster of `z` is at
Euclidean distance less than `T(z) / 10` from `z`. -/
theorem dist_lt_of_mem_cluster_of_connThreshold (hd : 1 ≤ d) (hz : z ∉ infiniteCluster ω)
    {u : Site d} (hu : u ∈ cluster ω z) :
    dist (toEuclidean u) (toEuclidean z) < (connThreshold ω z : ℝ) / 10 :=
  dist_lt_of_mem_cluster hd (one_le_connThreshold ω z)
    (forall_isPreGoodCube_of_connThreshold_le hfin le_rfl) hz hu

end Deterministic

/-! ### Translation covariance -/

/-- Translation by `v` is an isomorphism from the graph of open bonds of `shiftConfig v ω` in
`(· + v) ⁻¹' Q` onto the graph of open bonds of `ω` in `Q`. -/
def openGraphInShiftIso (v : Site d) (ω : Config d) (Q : Set (Site d)) :
    openGraphIn (shiftConfig v ω) ((· + v) ⁻¹' Q) ≃g openGraphIn ω Q where
  toEquiv := Equiv.addRight v
  map_rel_iff' {x y} := by
    change OpenAdj ω (x + v) (y + v) ∧ x + v ∈ Q ∧ y + v ∈ Q ↔
      OpenAdj (shiftConfig v ω) x y ∧ x + v ∈ Q ∧ y + v ∈ Q
    rw [openAdj_shiftConfig]

lemma preimage_add_latticeCube (v z : Site d) (N : ℕ) :
    (· + v) ⁻¹' latticeCube (z + v) N = latticeCube z N := by
  ext x
  simp only [Set.mem_preimage, latticeCube, Set.mem_ofPred_eq, Pi.add_apply,
    add_sub_add_right_eq_sub]

lemma reachable_openGraphIn_shiftConfig {v x y : Site d} {N : ℕ} :
    (openGraphIn (shiftConfig v ω) (latticeCube z N)).Reachable x y ↔
      (openGraphIn ω (latticeCube (z + v) N)).Reachable (x + v) (y + v) := by
  rw [← preimage_add_latticeCube v z N]
  exact (SimpleGraph.Iso.reachable_iff (φ := openGraphInShiftIso v ω _)).symm

lemma IsPreGoodCube.of_shiftConfig {v : Site d} {N : ℕ}
    (h : IsPreGoodCube (shiftConfig v ω) z N) : IsPreGoodCube ω (z + v) N := by
  have hQ : ∀ x, x + v ∈ latticeCube (z + v) N ↔ x ∈ latticeCube z N := fun x =>
    Set.ext_iff.1 (preimage_add_latticeCube v z N) x
  obtain ⟨c, hc, hcross, hsmall⟩ := h
  unfold IsPreGoodCube
  refine ⟨c + v, (hQ c).2 hc, fun i s hs => ?_, fun x hx hcx y hxy => ?_⟩
  · obtain ⟨y, hy, hcy, hyi⟩ := hcross i s hs
    refine ⟨y + v, (hQ y).2 hy, reachable_openGraphIn_shiftConfig.1 hcy, ?_⟩
    simp only [Pi.add_apply, hyi]
    ring
  · have hx' : x - v ∈ latticeCube z N := (hQ _).1 (by rwa [sub_add_cancel])
    have hcx' : ¬ (openGraphIn (shiftConfig v ω) (latticeCube z N)).Reachable c (x - v) := by
      rwa [reachable_openGraphIn_shiftConfig, sub_add_cancel]
    have hxy' : (openGraphIn (shiftConfig v ω) (latticeCube z N)).Reachable (x - v) (y - v) := by
      rwa [reachable_openGraphIn_shiftConfig, sub_add_cancel, sub_add_cancel]
    have := hsmall (x - v) hx' hcx' (y - v) hxy'
    rwa [toEuclidean_sub, toEuclidean_sub, dist_sub_right] at this

lemma shiftConfig_neg_shiftConfig (v : Site d) (ω : Config d) :
    shiftConfig (-v) (shiftConfig v ω) = ω := by
  funext b
  simp [shiftConfig]

/-- The cube of center `z` is pre-good for `shiftConfig v ω` exactly when the cube of center
`z + v` and the same size is pre-good for `ω`. -/
lemma isPreGoodCube_shiftConfig {v : Site d} {N : ℕ} :
    IsPreGoodCube (shiftConfig v ω) z N ↔ IsPreGoodCube ω (z + v) N := by
  refine ⟨IsPreGoodCube.of_shiftConfig, fun h => ?_⟩
  have h' := IsPreGoodCube.of_shiftConfig (v := -v) (z := z + v)
    (by rwa [shiftConfig_neg_shiftConfig] : IsPreGoodCube (shiftConfig (-v) (shiftConfig v ω))
      (z + v) N)
  rwa [add_neg_cancel_right] at h'

/-- **Translation covariance** of the connectivity threshold. -/
theorem connThreshold_shiftConfig (v : Site d) (ω : Config d) (z : Site d) :
    connThreshold (shiftConfig v ω) z = connThreshold ω (z + v) := by
  simp only [connThreshold, isPreGoodCube_shiftConfig]

/-! ### The tail of the threshold -/

section Probability

variable {p : unitInterval}

/-- Under the good-cube estimate, a cube of size `N` fails to be pre-good with probability at
most `C exp(-N / C)`. -/
lemma measure_not_isPreGoodCube_le {C : ℝ} (hC : 0 < C)
    (hest : ∀ (z : Site d) (N : ℕ),
      1 - C * Real.exp (-(N : ℝ) / C) ≤ (percolation d p).real {ω | IsGoodCube ω z N})
    (z : Site d) (N : ℕ) :
    percolation d p {ω | ¬ IsPreGoodCube ω z N} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / C)) := by
  have hsub : {ω : Config d | ¬ IsPreGoodCube ω z N} ⊆ {ω | IsGoodCube ω z N}ᶜ :=
    fun ω hω h => hω h.1
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity), ← measureReal_def,
    probReal_compl_eq_one_sub (measurableSet_isGoodCube z N)]
  linarith [hest z N]

/-- **The tail of the connectivity threshold.** Under the good-cube estimate there is `A > 0`,
depending on `d` and `p` only, such that `ℙ(T(z) ≥ t) ≤ A exp(-t / A)` for every center `z` and
every real `t`. -/
theorem exists_measureReal_le_connThreshold_le (hp : GoodCubeEstimate d p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (z : Site d) (t : ℝ),
      (percolation d p).real {ω | t ≤ (connThreshold ω z : ℝ)} ≤ A * Real.exp (-t / A) := by
  obtain ⟨C, hC, hest⟩ := hp
  have hsum : Summable fun n : ℕ => Real.exp (-(n : ℝ) / C) := by
    refine (Real.summable_exp_nat_mul_iff.2 (?_ : -1 / C < 0)).congr fun n => ?_
    · exact div_neg_of_neg_of_pos (by norm_num) hC
    · simp only [mul_div_assoc', mul_neg_one]
  set G : ℝ := ∑' n : ℕ, Real.exp (-(n : ℝ) / C) with hG
  have hG0 : 0 ≤ G := tsum_nonneg fun n => (Real.exp_pos _).le
  set B : ℝ := C * G * Real.exp (1 / C) with hB
  set A : ℝ := max (max B C) 2 with hA
  have hAB : B ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hAC : C ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA2 : 2 ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  refine ⟨A, hA0, fun z t => ?_⟩
  rcases le_or_gt t 1 with ht | ht
  · -- For `t ≤ 1` the bound is at least `1`.
    refine measureReal_le_one.trans ?_
    have h₁ := Real.add_one_le_exp (-t / A)
    have h₂ : t / A ≤ 1 / 2 := by
      rw [div_le_iff₀ hA0]
      linarith
    have h₃ : (1 / 2 : ℝ) ≤ Real.exp (-t / A) := by
      rw [neg_div] at h₁ ⊢
      linarith
    calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
      _ ≤ A * Real.exp (-t / A) := mul_le_mul hA2 h₃ (by norm_num) hA0.le
  · -- For `t > 1`, a union bound over the cubes of sizes at least `m = ⌈t - 1⌉`.
    set m := ⌈t - 1⌉₊ with hm
    have hsub : {ω | t ≤ (connThreshold ω z : ℝ)} ⊆
        ⋃ n : ℕ, {ω | ¬ IsPreGoodCube ω z (m + n)} := by
      intro ω hω
      obtain ⟨N, hN, htN⟩ := exists_not_isPreGoodCube_of_le_connThreshold ht hω
      have hmN : m ≤ N := Nat.ceil_le.2 (by linarith)
      exact Set.mem_iUnion.2 ⟨N - m, by rwa [Nat.add_sub_cancel' hmN]⟩
    have hμ : percolation d p (⋃ n : ℕ, {ω | ¬ IsPreGoodCube ω z (m + n)}) ≤
        ENNReal.ofReal (C * Real.exp (-(m : ℝ) / C) * G) := by
      refine (measure_iUnion_le _).trans ?_
      rw [hG, ← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum.mul_left _)]
      refine ENNReal.tsum_le_tsum fun n =>
        (measure_not_isPreGoodCube_le hC hest z (m + n)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc, ← Real.exp_add]
      push_cast
      ring_nf
      rfl
    have h₁ : (percolation d p).real {ω | t ≤ (connThreshold ω z : ℝ)} ≤
        C * Real.exp (-(m : ℝ) / C) * G :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans
        (ENNReal.toReal_le_of_le_ofReal (by positivity) hμ)
    have hmt : t - 1 ≤ m := Nat.le_ceil _
    have h₂ : Real.exp (-(m : ℝ) / C) ≤ Real.exp (1 / C) * Real.exp (-t / C) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hC.le
    have h₃ : Real.exp (-t / C) ≤ Real.exp (-t / A) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by linarith) hC hAC
    calc (percolation d p).real {ω | t ≤ (connThreshold ω z : ℝ)}
        ≤ C * Real.exp (-(m : ℝ) / C) * G := h₁
      _ ≤ C * (Real.exp (1 / C) * Real.exp (-t / C)) * G := by gcongr
      _ = B * Real.exp (-t / C) := by rw [hB]; ring
      _ ≤ A * Real.exp (-t / A) := mul_le_mul hAB h₃ (Real.exp_pos _).le hA0.le

/-! ### Almost sure statements -/

/-- Under the good-cube estimate, almost surely, for every center `z`, all large cubes of center
`z` are pre-good. -/
theorem ae_forall_eventually_isPreGoodCube (hp : GoodCubeEstimate d p) :
    ∀ᵐ ω ∂(percolation d p), ∀ z : Site d, ∀ᶠ N in atTop, IsPreGoodCube ω z N := by
  rw [ae_all_iff]
  intro z
  filter_upwards [ae_eventually_isGoodCube hp z] with ω hω
  exact hω.mono fun _ hN => hN.1

/-- **Polylogarithmic connectivity thresholds.** Under the good-cube estimate, almost surely, for
every `C₀` and all large `l`, every site `z` with `|z|_∞ ≤ l^{C₀}` has `T(z) ≤ (log l)^2`. -/
theorem ae_connThreshold_le_log_sq (hp : GoodCubeEstimate d p) :
    ∀ᵐ ω ∂(percolation d p), ∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ z : Site d,
      (∀ i, (|z i| : ℝ) ≤ (l : ℝ) ^ C₀) → (connThreshold ω z : ℝ) ≤ Real.log l ^ 2 := by
  obtain ⟨A, hA, htail⟩ := exists_measureReal_le_connThreshold_le hp
  have htail' : ∀ (z : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ (fun z ω => (connThreshold ω z : ℝ)) z ω} ≤
        A * Real.exp (-(R ^ (1 : ℝ)) / A) := fun z R _ => by
    simpa only [Real.rpow_one] using htail z R
  filter_upwards [ae_forall_eventually_le_log_rpow hA one_pos htail'] with ω hω C₀
  filter_upwards [hω C₀] with l hl z hz
  have h := hl z hz
  rwa [div_one, Real.rpow_two] at h

/-- **Connectivity above polylogarithmic thresholds.** Under the good-cube estimate, in
dimension `d ≥ 1`, almost surely:
* for every `C₀` and all large `l`, every site `z` with `|z|_∞ ≤ l^{C₀}` has `T(z) ≤ (log l)^2`;
* for every center `z` and every scale `s ≥ T(z)`, two sites of `C∞` at Euclidean distance at
  most `s` from `z` are joined by an open path in the closed Euclidean ball of radius `3 √d s`
  about `z`;
* for every center `z` and every scale `s ≥ T(z)`, an open path from `z` to a site `u` with
  `|u - z|_∞ > s` implies `z ∈ C∞`;
* for every center `z ∉ C∞`, every site of the open cluster of `z` is at Euclidean distance less
  than `T(z) / 10` from `z`. -/
theorem ae_connectivity (hd : 1 ≤ d) (hp : GoodCubeEstimate d p) :
    ∀ᵐ ω ∂(percolation d p),
      (∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ z : Site d,
        (∀ i, (|z i| : ℝ) ≤ (l : ℝ) ^ C₀) → (connThreshold ω z : ℝ) ≤ Real.log l ^ 2) ∧
      ∀ z : Site d,
        (∀ s : ℝ, (connThreshold ω z : ℝ) ≤ s →
          ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω,
            dist (toEuclidean x) (toEuclidean z) ≤ s → dist (toEuclidean y) (toEuclidean z) ≤ s →
            (openGraphIn ω
              {w | dist (toEuclidean w) (toEuclidean z) ≤ 3 * Real.sqrt d * s}).Reachable x y) ∧
        (∀ s : ℝ, (connThreshold ω z : ℝ) ≤ s → ∀ u, (openGraph ω).Reachable z u →
          (∃ k, s < |(u k : ℝ) - z k|) → z ∈ infiniteCluster ω) ∧
        (z ∉ infiniteCluster ω → ∀ u ∈ cluster ω z,
          dist (toEuclidean u) (toEuclidean z) < (connThreshold ω z : ℝ) / 10) := by
  filter_upwards [ae_connThreshold_le_log_sq hp, ae_forall_eventually_isPreGoodCube hp]
    with ω h₁ h₂
  exact ⟨h₁, fun z =>
    ⟨fun _ hs _ hx _ hy hxs hys => reachable_of_dist_le_of_connThreshold_le (h₂ z) hs hx hy hxs hys,
      fun _ hs _ hzu hu => mem_infiniteCluster_of_reachable_of_lt_abs (h₂ z) hd hs hzu hu,
      fun hz _ hu => dist_lt_of_mem_cluster_of_connThreshold (h₂ z) hd hz hu⟩⟩

end Probability

end SandpileBall
