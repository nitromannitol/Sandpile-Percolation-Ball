import SandpilePercolationBall.Percolation.ConnectivityThreshold
import SandpilePercolationBall.Percolation.SparseFailuresIndep

/-!
# Local membership labels

Membership in the infinite cluster `C∞` is not a local property of the configuration. Its local
substitute at the cube `Q_R(c)` of center `c` and size `R` is the *local label*: a site `x` is
labelled when it is joined, by an open path with both endpoints of every bond in `Q_R(c)`, to the
boundary layer of `Q_R(c)`, that is to a site `w` with `|w_i - c_i| ≥ R` for some coordinate `i`.
A site outside `Q_R(c)` is labelled. The label only depends on the bonds with base point in
`Q_R(c)`, which are the bonds of `bondsNear c R`.

Every site of `C∞` is labelled at every scale: its open cluster leaves the finite cube, and the
part of an open path before its first exit ends on the boundary layer. Labels decrease with the
scale, and a site labelled at arbitrarily large scales has an unbounded, hence infinite, open
cluster. Therefore `x ∈ C∞` if and only if `x` is labelled at every scale. In particular, if the
labels at a sequence of unbounded scales `R_j` agree at `x` from each scale to the next, then the
label of `x` at the scale `R_0` is its membership in `C∞` (consistency to infinity). Nothing
beyond this agreement is needed: the agreement fails exactly for the sites with a finite open
cluster reaching the boundary layer at one scale but not at the next.

Labels are covariant under the shifts of configurations: the label of `x` at `Q_R(c)` for
`shiftConfig v ω` is the label of `x + v` at `Q_R(c + v)` for `ω`.

## Main definitions

* `localLabel ω c R x`: the local label of `x` at the cube `Q_R(c)`.
* `labelsAgree c r R R' ω`: the labels at the scales `R` and `R'` agree on `Q_r(c)`.

## Main statements

* `dependsOn_localLabel`, `dependsOn_labelsAgree`: locality.
* `localLabel_of_mem_infiniteCluster`, `localLabel.mono`,
  `mem_infiniteCluster_of_forall_exists_localLabel`, `mem_infiniteCluster_iff_forall_localLabel`.
* `localLabel_iff_mem_infiniteCluster_of_iff_succ`,
  `localLabel_iff_mem_infiniteCluster_of_labelsAgree`: consistency to infinity.
* `localLabel_shiftConfig`: translation covariance.
-/

open Filter

namespace SandpileBall

variable {d : ℕ} {ω : Config d} {c x : Site d} {R : ℕ}

/-! ### Bonds near a site and lattice cubes -/

/-- For an integer radius, the bonds near `c` are the bonds with base point in the lattice cube
of center `c`. -/
theorem mem_bondsNear_natCast_iff {c : Site d} {N : ℕ} {b : Bond d} :
    b ∈ bondsNear c N ↔ b.1 ∈ latticeCube c N := by
  simp only [mem_bondsNear, latticeCube, Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  norm_cast

theorem finite_bondsNear_natCast (c : Site d) (N : ℕ) : (bondsNear c N).Finite :=
  ((finite_latticeCube c N).prod Set.finite_univ).subset fun _ hb =>
    ⟨mem_bondsNear_natCast_iff.1 hb, Set.mem_univ _⟩

/-- Bond sets near sites are covariant under translations. -/
theorem add_mem_bondsNear_add_iff {z v x : Site d} {i : Fin d} {r : ℝ} :
    (x + v, i) ∈ bondsNear (z + v) r ↔ (x, i) ∈ bondsNear z r := by
  simp only [mem_bondsNear, Pi.add_apply, Int.cast_add, add_sub_add_right_eq_sub]

/-! ### Local labels -/

/-- The *local label* of `x` at the cube of center `c` and size `R`: the site `x` is joined by an
open path inside the cube to a site `w` of its boundary layer, `|w_i - c_i| ≥ R` for some `i`.
Every site outside the cube is labelled. -/
def localLabel (ω : Config d) (c : Site d) (R : ℕ) (x : Site d) : Prop :=
  ∃ w, (openGraphIn ω (latticeCube c R)).Reachable x w ∧ ∃ i, (R : ℤ) ≤ |w i - c i|

/-- **Locality.** The local label at the cube of center `c` and size `R` only depends on the
bonds of `bondsNear c R`. -/
theorem dependsOn_localLabel (c : Site d) (R : ℕ) (x : Site d) :
    DependsOn (fun ω : Config d => localLabel ω c R x) (bondsNear c R) := by
  intro ω ω' h
  have hG : openGraphIn ω (latticeCube c R) = openGraphIn ω' (latticeCube c R) :=
    openGraphIn_congr fun y hy i => h (y, i) (mem_bondsNear_natCast_iff.2 hy)
  simp only [localLabel, hG]

lemma localLabel_congr {ω ω' : Config d} (h : ∀ b ∈ bondsNear c R, ω b = ω' b) (x : Site d) :
    localLabel ω c R x ↔ localLabel ω' c R x :=
  (dependsOn_localLabel c R x h).to_iff

/-- A site joined by an open path to a site outside the cube of center `c` and size `R` is
labelled at this cube: the part of the path before its first exit ends on the boundary layer. -/
theorem localLabel_of_reachable_notMem {u : Site d} (hxu : (openGraph ω).Reachable x u)
    (hu : u ∉ latticeCube c R) : localLabel ω c R x := by
  by_cases hx : x ∈ latticeCube c R
  · obtain ⟨w, -, hxw, w', hw', hww'⟩ := exists_exit_of_reachable hx hu hxu
    simp only [latticeCube, Set.mem_ofPred_eq, not_forall, not_le] at hw'
    obtain ⟨i, hi⟩ := hw'
    have h₁ := abs_sub_abs_le_abs_sub (w' i - c i) (w i - c i)
    rw [sub_sub_sub_cancel_right] at h₁
    have h₂ := hww'.abs_sub_apply_le i
    exact ⟨w, hxw, i, by linarith⟩
  · simp only [latticeCube, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨x, .refl x, i, hi.le⟩

/-- A labelled site is joined by an open path to a site at sup-distance at least `R` from `c`. -/
lemma localLabel.exists_mem_cluster (h : localLabel ω c R x) :
    ∃ w ∈ cluster ω x, ∃ i, (R : ℤ) ≤ |w i - c i| := by
  obtain ⟨w, hxw, hw⟩ := h
  exact ⟨w, hxw.mono (openGraphIn_le_openGraph ω _), hw⟩

/-- Every site of the infinite cluster is labelled, at every cube. -/
theorem localLabel_of_mem_infiniteCluster (hx : x ∈ infiniteCluster ω) :
    localLabel ω c R x := by
  obtain ⟨u, hu, huQ⟩ := (Set.Infinite.sdiff hx (finite_latticeCube c R)).nonempty
  exact localLabel_of_reachable_notMem hu huQ

/-- **Monotonicity.** Local labels decrease with the size of the cube. -/
theorem localLabel.mono {R' : ℕ} (h : localLabel ω c R' x) (hR : R ≤ R') :
    localLabel ω c R x := by
  obtain ⟨w, hxw, i, hi⟩ := h
  by_cases hw : w ∈ latticeCube c R
  · have hR' : R' = R := by
      have := hw i
      omega
    subst hR'
    exact ⟨w, hxw, i, hi⟩
  · exact localLabel_of_reachable_notMem (hxw.mono (openGraphIn_le_openGraph ω _)) hw

/-- A site labelled at cubes of center `c` and arbitrarily large sizes is in the infinite
cluster: its open cluster is unbounded. -/
theorem mem_infiniteCluster_of_forall_exists_localLabel
    (h : ∀ N : ℕ, ∃ R, N ≤ R ∧ localLabel ω c R x) : x ∈ infiniteCluster ω := by
  by_contra hfin
  have hfin' : (cluster ω x).Finite := Set.not_infinite.1 hfin
  obtain ⟨B, hB⟩ := (hfin'.image fun w => ∑ i, |w i - c i|).bddAbove
  obtain ⟨R, hNR, hR⟩ := h (B.toNat + 1)
  obtain ⟨w, hw, i, hi⟩ := hR.exists_mem_cluster
  have h₁ : ∑ j, |w j - c j| ≤ B := hB ⟨w, hw, rfl⟩
  have h₂ : |w i - c i| ≤ ∑ j, |w j - c j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (w j - c j)) (Finset.mem_univ i)
  have h₃ := Int.self_le_toNat B
  have h₄ : ((B.toNat + 1 : ℕ) : ℤ) ≤ R := by exact_mod_cast hNR
  push_cast at h₄
  omega

/-- A site is in the infinite cluster exactly when it is labelled at every cube of center
`c`. -/
theorem mem_infiniteCluster_iff_forall_localLabel :
    x ∈ infiniteCluster ω ↔ ∀ R, localLabel ω c R x :=
  ⟨fun hx _ => localLabel_of_mem_infiniteCluster hx,
    fun h => mem_infiniteCluster_of_forall_exists_localLabel fun N => ⟨N, le_rfl, h N⟩⟩

/-! ### Consistency to infinity -/

/-- **Consistency to infinity.** Let `R_j` be unbounded sizes. If the label of `x` at the cube of
center `c` and size `R_j` equals its label at size `R_{j+1}` for every `j`, then its label at size
`R_0` is its membership in the infinite cluster. -/
theorem localLabel_iff_mem_infiniteCluster_of_iff_succ {R : ℕ → ℕ} (hR : ∀ N, ∃ j, N ≤ R j)
    (h : ∀ j, localLabel ω c (R j) x ↔ localLabel ω c (R (j + 1)) x) :
    localLabel ω c (R 0) x ↔ x ∈ infiniteCluster ω := by
  have hall : ∀ j, localLabel ω c (R 0) x ↔ localLabel ω c (R j) x := by
    intro j
    induction j with
    | zero => exact Iff.rfl
    | succ j ih => exact ih.trans (h j)
  refine ⟨fun h₀ => mem_infiniteCluster_of_forall_exists_localLabel (c := c) fun N => ?_,
    localLabel_of_mem_infiniteCluster⟩
  obtain ⟨j, hj⟩ := hR N
  exact ⟨R j, hj, (hall j).1 h₀⟩

/-- The local labels at the sizes `R` and `R'` agree on the cube of center `c` and size `r`. -/
def labelsAgree (c : Site d) (r R R' : ℕ) (ω : Config d) : Prop :=
  ∀ x ∈ latticeCube c r, localLabel ω c R x ↔ localLabel ω c R' x

/-- **Consistency to infinity.** Let `R_j` be unbounded sizes. If the labels at the sizes `R_j`
and `R_{j+1}` agree on the cube of center `c` and size `r` for every `j`, then on this cube the
labels at size `R_0` are the memberships in the infinite cluster. -/
theorem localLabel_iff_mem_infiniteCluster_of_labelsAgree {r : ℕ} {R : ℕ → ℕ}
    (hR : ∀ N, ∃ j, N ≤ R j) (h : ∀ j, labelsAgree c r (R j) (R (j + 1)) ω)
    (hx : x ∈ latticeCube c r) : localLabel ω c (R 0) x ↔ x ∈ infiniteCluster ω :=
  localLabel_iff_mem_infiniteCluster_of_iff_succ hR fun j => h j x hx

/-- **Locality** of the agreement of labels: for `R ≤ R'` it only depends on the bonds of
`bondsNear c R'`. -/
theorem dependsOn_labelsAgree (c : Site d) (r : ℕ) {R R' : ℕ} (hR : R ≤ R') :
    DependsOn (labelsAgree c r R R') (bondsNear c R') := by
  intro ω ω' h
  have h' : ∀ b ∈ bondsNear c R, ω b = ω' b :=
    fun b hb => h b (bondsNear_mono (by exact_mod_cast hR) hb)
  exact propext (forall₂_congr fun x _ => by rw [localLabel_congr h' x, localLabel_congr h x])

/-- The labels at the sizes `R ≤ R'` disagree only at sites outside the infinite cluster which are
labelled at size `R`. -/
theorem labelsAgree_of_forall {r R R' : ℕ} (hR : R ≤ R')
    (h : ∀ x ∈ latticeCube c r, localLabel ω c R x → x ∈ infiniteCluster ω) :
    labelsAgree c r R R' ω := fun x hx =>
  ⟨fun hl => localLabel_of_mem_infiniteCluster (h x hx hl), fun hl => hl.mono hR⟩

/-! ### Translation covariance -/

/-- **Translation covariance** of the local labels. -/
theorem localLabel_shiftConfig {v : Site d} :
    localLabel (shiftConfig v ω) c R x ↔ localLabel ω (c + v) R (x + v) := by
  have habs : ∀ w : Site d, ∀ i, |(w + v) i - (c + v) i| = |w i - c i| := fun w i => by
    simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  constructor
  · rintro ⟨w, hxw, i, hi⟩
    exact ⟨w + v, reachable_openGraphIn_shiftConfig.1 hxw, i, by rwa [habs]⟩
  · rintro ⟨w, hxw, i, hi⟩
    refine ⟨w - v, reachable_openGraphIn_shiftConfig.2 (by rwa [sub_add_cancel]), i, ?_⟩
    rwa [← habs, sub_add_cancel]

end SandpileBall
