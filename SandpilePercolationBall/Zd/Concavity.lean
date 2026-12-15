import SandpilePercolationBall.Zd.Statement

/-!
# Concavity of an infimal convolution

**Lemma 9.8.** Let `S ⊂ ℤ^d` be finite and nonempty, let `ψ : ℤ^d → ℤ` and let `h > 0`. Put
`F_h(X) = min_{m ∈ S} {h² ψ(m) + |X - h m|² / 2}` and `q_h(X) = dist(X, h ℤ^d)² / 2`. Let `B` be an
open ball such that for every `X ∈ B`, every minimizer `m` of `F_h(X)` has all its neighbors in `S`
and satisfies `Δψ(m) ≤ 0`. Then `F_h - q_h` is concave on `B`.

The Lean statement is `SandpileBall.concaveOn_minCost_sub_halfDistSq`. Here `Δ` is the standard
Laplacian, so the hypothesis `Δψ(m) ≤ 0` reads `0 ≤ laplacian (allOpen d) ψ m`. The function
`q_h` is the sum over the coordinates of `dist(X_i, h ℤ)² / 2`, which is `dist(X, h ℤ^d)² / 2`.

The proof follows Steps 1–4 of the paper. Step 1 says that at a minimizer the increments of `ψ` are
determined by the nearest lattice point. Steps 2 and 3 are combined into the statement that
`F_h - q_h` has, at every point lying on at most one hyperplane `{X_i / h ∈ ℤ + 1/2}`, an affine
function that lies above it near that point and touches it at that point
(`exists_local_support`). Such local support along a segment gives concavity on the segment
(`chord_le_of_local_support`). Step 4 approximates an arbitrary segment in `B` by segments that
meet no two hyperplanes at the same point (`exists_good_approx`), and uses continuity.
-/

open Filter Topology

namespace SandpileBall
namespace Concavity

variable {d : ℕ}

/-- The distance from the real number `x` to `h ℤ`. -/
noncomputable def latDist (h x : ℝ) : ℝ :=
  Metric.infDist x (Set.range fun k : ℤ => h * (k : ℝ))

/-- `q_h(X) = dist(X, h ℤ^d)² / 2`, written coordinatewise. -/
noncomputable def halfDistSq (h : ℝ) (X : Space d) : ℝ :=
  ∑ i, latDist h (X i) ^ 2 / 2

/-- The cost `h² ψ(m) + |X - h m|² / 2` of the site `m`. -/
noncomputable def siteCost (h : ℝ) (ψ : Site d → ℤ) (m : Site d) (X : Space d) : ℝ :=
  h ^ 2 * ψ m + ‖X - h • toEuclidean m‖ ^ 2 / 2

/-- `F_h(X) = min_{m ∈ S} {h² ψ(m) + |X - h m|² / 2}`. -/
noncomputable def minCost (h : ℝ) (S : Finset (Site d)) (hS : S.Nonempty) (ψ : Site d → ℤ)
    (X : Space d) : ℝ :=
  S.inf' hS fun m => siteCost h ψ m X

/-- `m` is a minimizer of `F_h(X)`. -/
def IsMinSite (h : ℝ) (S : Finset (Site d)) (ψ : Site d → ℤ) (X : Space d) (m : Site d) : Prop :=
  m ∈ S ∧ ∀ m' ∈ S, siteCost h ψ m X ≤ siteCost h ψ m' X

/-- `X` lies on the hyperplane `{X_i / h ∈ ℤ + 1/2}`. -/
def OnWall (h : ℝ) (X : Space d) (i : Fin d) : Prop :=
  ∃ l : ℤ, X i = h * ((l : ℝ) + 1 / 2)

/-- No point of the line through `P` and `Q` lies on two of the hyperplanes. -/
def GoodSeg (h : ℝ) (P Q : Space d) : Prop :=
  ∀ (t : ℝ) (i j : Fin d), OnWall h (P + t • (Q - P)) i → OnWall h (P + t • (Q - P)) j → i = j

/-- Near `X0` the function `G` lies below an affine function that equals `G` at `X0`. -/
abbrev HasLocalSupport (G : Space d → ℝ) (X0 : Space d) : Prop :=
  ∃ (α : ℝ) (v : Fin d → ℝ), G X0 = α + ∑ j, v j * X0 j ∧
    ∀ᶠ Y in 𝓝 X0, G Y ≤ α + ∑ j, v j * Y j

/-! ### Elementary facts -/

lemma continuous_coord (j : Fin d) : Continuous fun Y : Space d => Y j :=
  (EuclideanSpace.proj j).continuous

lemma eq_mul_of_div_eq {h x y : ℝ} (hh : h ≠ 0) (hxy : x / h = y) : x = h * y := by
  rw [← hxy]; field_simp

lemma latDist_le (h x : ℝ) (k : ℤ) : latDist h x ≤ |x - h * k| := by
  unfold latDist
  have := Metric.infDist_le_dist_of_mem (x := x) (s := Set.range fun k : ℤ => h * (k : ℝ))
    ⟨k, rfl⟩
  simpa [Real.dist_eq] using this

lemma latDist_eq_of_abs_le {h : ℝ} (hh : 0 < h) {x : ℝ} (a : ℤ) (hx : |x / h - a| ≤ 1 / 2) :
    latDist h x = |x - h * a| := by
  refine le_antisymm (latDist_le h x a) ?_
  unfold latDist
  rw [Metric.le_infDist (Set.range_nonempty _)]
  rintro _ ⟨k, rfl⟩
  rw [Real.dist_eq]
  by_cases hk : k = a
  · subst hk; exact le_rfl
  · have h1 : (1 : ℝ) ≤ |(k : ℝ) - a| := by
      have : (1 : ℤ) ≤ |k - a| := Int.one_le_abs (sub_ne_zero.mpr hk)
      exact_mod_cast this
    have e1 : ∀ y : ℝ, x - h * y = h * (x / h - y) := fun y => by field_simp
    rw [e1 a, e1 k, abs_mul, abs_mul, abs_of_pos hh]
    apply mul_le_mul_of_nonneg_left _ hh.le
    have h2 := abs_sub_le (k : ℝ) (x / h) a
    rw [abs_sub_comm (k : ℝ) (x / h)] at h2
    linarith

lemma abs_round_lt {h : ℝ} (hh : 0 < h) {X : Space d} {j : Fin d} (hnw : ¬ OnWall h X j) :
    |X j / h - ((round (X j / h) : ℤ) : ℝ)| < 1 / 2 := by
  refine lt_of_le_of_ne (abs_sub_round _) ?_
  intro heq
  apply hnw
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp heq with h1 | h1
  · refine ⟨round (X j / h), ?_⟩
    exact eq_mul_of_div_eq hh.ne' (by linarith)
  · refine ⟨round (X j / h) - 1, ?_⟩
    push_cast
    exact eq_mul_of_div_eq hh.ne' (by linarith)

lemma eventually_abs_lt {h : ℝ} (j : Fin d) (X0 : Space d) (c : ℝ) (hlt : |X0 j / h - c| < 1 / 2) :
    ∀ᶠ Y in 𝓝 X0, |Y j / h - c| < 1 / 2 := by
  have hc : Continuous fun Y : Space d => |Y j / h - c| := by
    have := continuous_coord (d := d) j
    fun_prop
  exact hc.continuousAt.eventually_lt continuousAt_const hlt

lemma norm_sub_smul_toEuclidean_sq (h : ℝ) (X : Space d) (m : Site d) :
    ‖X - h • toEuclidean m‖ ^ 2 = ∑ j, (X j - h * (m j : ℝ)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [toEuclidean]

lemma siteCost_eq (h : ℝ) (ψ : Site d → ℤ) (m : Site d) (X : Space d) :
    siteCost h ψ m X = h ^ 2 * ψ m + ∑ j, (X j - h * (m j : ℝ)) ^ 2 / 2 := by
  unfold siteCost
  rw [norm_sub_smul_toEuclidean_sq, Finset.sum_div]

lemma add_unitVec_eq (m : Site d) (i : Fin d) : m + unitVec i = m + (1 : ℤ) • unitVec i := by
  simp

lemma sub_unitVec_eq (m : Site d) (i : Fin d) : m - unitVec i = m + (-1 : ℤ) • unitVec i := by
  simp [sub_eq_add_neg]

lemma sum_sq_shift (h : ℝ) (X : Space d) (m : Site d) (i : Fin d) (c : ℤ) :
    ∑ j, (X j - h * ((m + c • unitVec i) j : ℤ)) ^ 2 / 2 =
      ∑ j, (X j - h * (m j : ℝ)) ^ 2 / 2 - h * c * (X i - h * m i) + h ^ 2 * c ^ 2 / 2 := by
  classical
  have key : ∀ j, (X j - h * (((m + c • unitVec i) j : ℤ) : ℝ)) ^ 2 / 2 =
      (X j - h * (m j : ℝ)) ^ 2 / 2 +
        if j = i then (-(h * c * (X i - h * m i)) + h ^ 2 * c ^ 2 / 2) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp [unitVec]
      ring
    · simp [unitVec, hj]
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']
  ring

lemma siteCost_shift (h : ℝ) (ψ : Site d → ℤ) (m : Site d) (i : Fin d) (c : ℤ) (X : Space d) :
    siteCost h ψ (m + c • unitVec i) X = siteCost h ψ m X +
      h ^ 2 * ((ψ (m + c • unitVec i) : ℝ) - ψ m) - h * c * (X i - h * m i) +
        h ^ 2 * c ^ 2 / 2 := by
  rw [siteCost_eq, siteCost_eq, sum_sq_shift]
  ring

lemma laplacian_allOpen_eq (ψ : Site d → ℤ) (m : Site d) :
    laplacian (allOpen d) ψ m =
      ∑ j, ((ψ m - ψ (m + unitVec j)) + (ψ m - ψ (m - unitVec j))) := by
  simp [laplacian, allOpen]

lemma minCost_eq {h : ℝ} {S : Finset (Site d)} {hS : S.Nonempty} {ψ : Site d → ℤ} {X : Space d}
    {m : Site d} (hm : IsMinSite h S ψ X m) : minCost h S hS ψ X = siteCost h ψ m X :=
  le_antisymm (Finset.inf'_le _ hm.1) (Finset.le_inf' hS _ hm.2)

lemma minCost_le {h : ℝ} {S : Finset (Site d)} {hS : S.Nonempty} {ψ : Site d → ℤ} {X : Space d}
    {m : Site d} (hm : m ∈ S) : minCost h S hS ψ X ≤ siteCost h ψ m X :=
  Finset.inf'_le _ hm

lemma continuous_siteCost (h : ℝ) (ψ : Site d → ℤ) (m : Site d) :
    Continuous (siteCost h ψ m) := by
  unfold siteCost
  fun_prop

lemma continuous_minCost (h : ℝ) (S : Finset (Site d)) (hS : S.Nonempty) (ψ : Site d → ℤ) :
    Continuous (minCost h S hS ψ) :=
  Continuous.finset_inf'_apply hS fun m _ => continuous_siteCost h ψ m

lemma continuous_halfDistSq (h : ℝ) : Continuous (halfDistSq (d := d) h) := by
  unfold halfDistSq latDist
  refine continuous_finsetSum _ fun i _ => ?_
  have := continuous_coord (d := d) i
  have h2 := (Metric.continuous_infDist_pt (Set.range fun k : ℤ => h * (k : ℝ))).comp this
  exact (h2.pow 2).div_const 2

lemma halfDistSq_eq_of_cell {h : ℝ} (hh : 0 < h) {X : Space d} {a : Site d}
    (hX : ∀ j, |X j / h - (a j : ℝ)| ≤ 1 / 2) :
    halfDistSq h X = ∑ j, (X j - h * (a j : ℝ)) ^ 2 / 2 := by
  unfold halfDistSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [latDist_eq_of_abs_le hh (a j) (hX j), sq_abs]

/-! ### The affine functions of the cells -/

/-- On the closed cell of the lattice point `a`, `siteCost m - q_h` equals this function, which is
affine in `Y`. -/
noncomputable def supp (h : ℝ) (ψ : Site d → ℤ) (m a : Site d) (Y : Space d) : ℝ :=
  siteCost h ψ m Y - ∑ j, (Y j - h * (a j : ℝ)) ^ 2 / 2

lemma supp_affine (h : ℝ) (ψ : Site d → ℤ) (m a : Site d) :
    ∃ (α : ℝ) (v : Fin d → ℝ), ∀ Y, supp h ψ m a Y = α + ∑ j, v j * Y j := by
  refine ⟨h ^ 2 * ψ m + ∑ j, h ^ 2 * ((m j : ℝ) ^ 2 - (a j : ℝ) ^ 2) / 2,
    fun j => h * ((a j : ℝ) - m j), fun Y => ?_⟩
  have e : ∑ j, (Y j - h * (m j : ℝ)) ^ 2 / 2 - ∑ j, (Y j - h * (a j : ℝ)) ^ 2 / 2 =
      ∑ j, h * ((a j : ℝ) - m j) * Y j + ∑ j, h ^ 2 * ((m j : ℝ) ^ 2 - (a j : ℝ) ^ 2) / 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold supp
  rw [siteCost_eq]
  linarith [e]

lemma supp_shift (h : ℝ) (ψ : Site d → ℤ) (m a : Site d) (i : Fin d) (Y : Space d)
    (hψ : ψ (m + unitVec i) - ψ m = a i - m i) :
    supp h ψ (m + unitVec i) (a + unitVec i) Y = supp h ψ m a Y := by
  unfold supp
  rw [add_unitVec_eq m i, add_unitVec_eq a i, siteCost_shift, sum_sq_shift]
  have : ((ψ (m + (1 : ℤ) • unitVec i) : ℤ) : ℝ) - ψ m = (a i : ℝ) - m i := by
    rw [← add_unitVec_eq]
    exact_mod_cast hψ
  rw [this]
  push_cast
  ring

lemma minCost_sub_le_supp {h : ℝ} (hh : 0 < h) {S : Finset (Site d)} {hS : S.Nonempty}
    {ψ : Site d → ℤ} {m a : Site d} {Y : Space d} (hm : m ∈ S)
    (hcell : ∀ j, |Y j / h - (a j : ℝ)| ≤ 1 / 2) :
    minCost h S hS ψ Y - halfDistSq h Y ≤ supp h ψ m a Y := by
  rw [halfDistSq_eq_of_cell hh hcell]
  unfold supp
  linarith [minCost_le (h := h) (hS := hS) (ψ := ψ) (X := Y) hm]

lemma minCost_sub_eq_supp {h : ℝ} (hh : 0 < h) {S : Finset (Site d)} {hS : S.Nonempty}
    {ψ : Site d → ℤ} {m a : Site d} {Y : Space d} (hm : IsMinSite h S ψ Y m)
    (hcell : ∀ j, |Y j / h - (a j : ℝ)| ≤ 1 / 2) :
    minCost h S hS ψ Y - halfDistSq h Y = supp h ψ m a Y := by
  rw [halfDistSq_eq_of_cell hh hcell, minCost_eq hm]
  unfold supp
  ring

/-! ### Step 1: the increments of `ψ` at a minimizer -/

lemma shift_lower_bound {h : ℝ} (hh : 0 < h) {S : Finset (Site d)} {ψ : Site d → ℤ}
    {X : Space d} {m : Site d} (hm : IsMinSite h S ψ X m) (i : Fin d) (c : ℤ)
    (hc : c = 1 ∨ c = -1) (hmem : m + c • unitVec i ∈ S) (y : ℝ) (hy : X i = h * y) :
    (c : ℝ) * (y - m i) - 1 / 2 ≤ ((ψ (m + c • unitVec i) - ψ m : ℤ) : ℝ) := by
  have h1 := hm.2 _ hmem
  rw [siteCost_shift] at h1
  have hc2 : (c : ℝ) ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have e : h ^ 2 * (c : ℝ) ^ 2 = h ^ 2 := by rw [hc2]; ring
  have hh2 : 0 < h ^ 2 := by positivity
  have h3 : h ^ 2 * ((c : ℝ) * (y - m i) - 1 / 2) ≤
      h ^ 2 * ((ψ (m + c • unitVec i) : ℝ) - ψ m) := by
    rw [hy] at h1
    nlinarith [h1, e]
  have := le_of_mul_le_mul_left h3 hh2
  push_cast
  exact this

/-- Step 1 of the paper, at a point `X` of one hyperplane `{X_i / h = l + 1/2}`: from a minimizer
`m` we get a minimizer `m'` with `ψ(m' + e_i) - ψ(m') = l - m'_i` and `m' + e_i ∈ S`. -/
lemma exists_adjusted_minimizer {h : ℝ} (hh : 0 < h) {S : Finset (Site d)} {ψ : Site d → ℤ}
    {X : Space d} {m : Site d} (hm : IsMinSite h S ψ X m)
    (hnb : ∀ i, m + unitVec i ∈ S ∧ m - unitVec i ∈ S) (hlap : 0 ≤ laplacian (allOpen d) ψ m)
    (i : Fin d) (l : ℤ) (hi : X i = h * ((l : ℝ) + 1 / 2))
    (hother : ∀ j, j ≠ i → ¬ OnWall h X j) :
    ∃ m', IsMinSite h S ψ X m' ∧ m' + unitVec i ∈ S ∧ ψ (m' + unitVec i) - ψ m' = l - m' i := by
  obtain ⟨P, hP⟩ : ∃ P : Fin d → ℤ, ∀ j, P j = ψ (m + unitVec j) - ψ m := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Fin d → ℤ, ∀ j, N j = ψ (m - unitVec j) - ψ m := ⟨_, fun _ => rfl⟩
  have hXy : ∀ j, X j = h * (X j / h) := fun j => by field_simp
  have hPb : ∀ j, (X j / h - m j) - 1 / 2 ≤ (P j : ℝ) := by
    intro j
    have := shift_lower_bound hh hm j 1 (Or.inl rfl) (by rw [← add_unitVec_eq]; exact (hnb j).1)
      (X j / h) (hXy j)
    rw [← add_unitVec_eq, ← hP] at this
    simpa using this
  have hNb : ∀ j, -(X j / h - m j) - 1 / 2 ≤ (N j : ℝ) := by
    intro j
    have := shift_lower_bound hh hm j (-1) (Or.inr rfl)
      (by rw [← sub_unitVec_eq]; exact (hnb j).2) (X j / h) (hXy j)
    rw [← sub_unitVec_eq, ← hN] at this
    push_cast at this
    linarith
  have hlap' : ∑ j, (P j + N j) ≤ 0 := by
    rw [laplacian_allOpen_eq] at hlap
    have : ∑ j, (P j + N j) = -∑ j, ((ψ m - ψ (m + unitVec j)) + (ψ m - ψ (m - unitVec j))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP, hN]
      ring
    linarith
  have hnn : ∀ j, j ≠ i → 0 ≤ P j + N j := by
    intro j hj
    by_contra hneg
    push Not at hneg
    have h1 : (P j : ℝ) + N j ≤ -1 := by
      have : P j + N j ≤ -1 := by omega
      exact_mod_cast this
    have e1 := hPb j
    have e2 := hNb j
    have e3 : X j / h = m j + P j + 1 / 2 := by linarith
    apply hother j hj
    refine ⟨m j + P j, ?_⟩
    push_cast
    exact eq_mul_of_div_eq hh.ne' e3
  have hyi : X i / h = l + 1 / 2 := by rw [hi]; field_simp
  have hPi : l - m i ≤ P i := by
    have := hPb i
    have h' : ((l - m i : ℤ) : ℝ) ≤ P i := by push_cast; linarith
    exact_mod_cast h'
  have hNi : m i - l - 1 ≤ N i := by
    have := hNb i
    have h' : ((m i - l - 1 : ℤ) : ℝ) ≤ N i := by push_cast; linarith
    exact_mod_cast h'
  have hsum_i : P i + N i ≤ 0 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j => P j + N j) (Finset.mem_univ i)
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, (P j + N j) :=
      Finset.sum_nonneg fun j hj => hnn j (Finset.ne_of_mem_erase hj)
    linarith
  rcases (by omega : P i = l - m i ∨ N i = m i - l - 1) with h1 | h2
  · refine ⟨m, hm, (hnb i).1, ?_⟩
    rw [← hP]; exact h1
  · have hN' : (ψ (m - unitVec i) : ℝ) - ψ m = (m i : ℝ) - l - 1 := by
      have := hN i
      have h3 : ψ (m - unitVec i) - ψ m = m i - l - 1 := by rw [← this]; exact h2
      have h4 : ((ψ (m - unitVec i) - ψ m : ℤ) : ℝ) = ((m i - l - 1 : ℤ) : ℝ) := by rw [h3]
      push_cast at h4
      exact h4
    have hc : siteCost h ψ (m - unitVec i) X = siteCost h ψ m X := by
      rw [sub_unitVec_eq, siteCost_shift]
      rw [← sub_unitVec_eq, hN', hi]
      push_cast
      ring
    refine ⟨m - unitVec i, ⟨(hnb i).2, fun m'' hm'' => ?_⟩, by simpa using hm.1, ?_⟩
    · rw [hc]; exact hm.2 m'' hm''
    · rw [sub_add_cancel]
      have h3 : ψ (m - unitVec i) - ψ m = m i - l - 1 := by rw [← hN i]; exact h2
      have h5 : (m - unitVec i) i = m i - 1 := by simp [unitVec]
      rw [h5]
      omega

/-! ### Steps 2 and 3: local support -/

/-- Steps 2 and 3 of the paper: at a point of `B` on at most one hyperplane, `F_h - q_h` has a
local affine majorant that touches it at that point. -/
lemma exists_local_support {h : ℝ} (hh : 0 < h) {S : Finset (Site d)} (hS : S.Nonempty)
    {ψ : Site d → ℤ} {B : Set (Space d)}
    (hB : ∀ X ∈ B, ∀ m, IsMinSite h S ψ X m →
      (∀ i, m + unitVec i ∈ S ∧ m - unitVec i ∈ S) ∧ 0 ≤ laplacian (allOpen d) ψ m)
    {X0 : Space d} (hX0 : X0 ∈ B) (hone : ∀ i j, OnWall h X0 i → OnWall h X0 j → i = j) :
    HasLocalSupport (fun X => minCost h S hS ψ X - halfDistSq h X) X0 := by
  classical
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image S (fun m => siteCost h ψ m X0) hS
  have hm : IsMinSite h S ψ X0 m := ⟨hmS, hmin⟩
  by_cases hwall : ∃ i, OnWall h X0 i
  · obtain ⟨i, l, hi⟩ := hwall
    have hother : ∀ j, j ≠ i → ¬ OnWall h X0 j := fun j hj hw => hj (hone j i hw ⟨l, hi⟩)
    obtain ⟨hnb, hlap⟩ := hB X0 hX0 m hm
    obtain ⟨m', hm', hm'e, hψ⟩ := exists_adjusted_minimizer hh hm hnb hlap i l hi hother
    let a : Site d := fun j => if j = i then l else round (X0 j / h)
    have ha_i : a i = l := by simp [a]
    have ha_j : ∀ j, j ≠ i → a j = round (X0 j / h) := fun j hj => by simp [a, hj]
    obtain ⟨α, v, hsupp⟩ := supp_affine h ψ m' a
    have hyi : X0 i / h = l + 1 / 2 := by rw [hi]; field_simp
    have hcell0 : ∀ j, |X0 j / h - (a j : ℝ)| ≤ 1 / 2 := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [ha_i, hyi]
        norm_num
      · rw [ha_j j hj]
        exact (abs_round_lt hh (hother j hj)).le
    refine ⟨α, v, ?_, ?_⟩
    · change minCost h S hS ψ X0 - halfDistSq h X0 = _
      rw [← hsupp X0, minCost_sub_eq_supp hh hm' hcell0]
    · have hev1 : ∀ᶠ Y in 𝓝 X0, ∀ j, j ≠ i → |Y j / h - (a j : ℝ)| < 1 / 2 := by
        refine Filter.eventually_all.2 fun j => ?_
        by_cases hj : j = i
        · exact Filter.Eventually.of_forall fun Y hji => absurd hj hji
        · have := eventually_abs_lt (h := h) j X0 (a j : ℝ)
            (by rw [ha_j j hj]; exact abs_round_lt hh (hother j hj))
          filter_upwards [this] with Y hY _ using hY
      have hev2 : ∀ᶠ Y in 𝓝 X0, |Y i / h - ((l : ℝ) + 1 / 2)| < 1 / 2 :=
        eventually_abs_lt (h := h) i X0 _ (by rw [hyi]; norm_num)
      filter_upwards [hev1, hev2] with Y hY1 hY2
      rw [← hsupp Y]
      have hlt := abs_lt.1 hY2
      by_cases hle : Y i / h ≤ (l : ℝ) + 1 / 2
      · refine minCost_sub_le_supp hh hm'.1 fun j => ?_
        by_cases hj : j = i
        · subst hj
          rw [ha_i, abs_le]
          constructor <;> linarith [hlt.1, hlt.2]
        · exact (hY1 j hj).le
      · push Not at hle
        have hsh := supp_shift h ψ m' a i Y (by rw [ha_i]; exact hψ)
        rw [← hsh]
        refine minCost_sub_le_supp hh hm'e fun j => ?_
        by_cases hj : j = i
        · subst hj
          simp only [Pi.add_apply, ha_i, unitVec, Pi.single_eq_same]
          rw [abs_le]
          push_cast
          constructor <;> linarith [hlt.1, hlt.2]
        · simp only [Pi.add_apply, unitVec, Pi.single_apply, hj, ite_false, add_zero]
          exact (hY1 j hj).le
  · push Not at hwall
    obtain ⟨α, v, hsupp⟩ := supp_affine h ψ m (fun j => round (X0 j / h))
    have hlt : ∀ j, |X0 j / h - ((round (X0 j / h) : ℤ) : ℝ)| < 1 / 2 :=
      fun j => abs_round_lt hh (hwall j)
    refine ⟨α, v, ?_, ?_⟩
    · change minCost h S hS ψ X0 - halfDistSq h X0 = _
      rw [← hsupp X0, minCost_sub_eq_supp hh hm (fun j => (hlt j).le)]
    · have hev : ∀ᶠ Y in 𝓝 X0, ∀ j, |Y j / h - ((round (X0 j / h) : ℤ) : ℝ)| < 1 / 2 :=
        Filter.eventually_all.2 fun j => eventually_abs_lt (h := h) j X0 _ (hlt j)
      filter_upwards [hev] with Y hY
      rw [← hsupp Y]
      exact minCost_sub_le_supp hh hmS (fun j => (hY j).le)

/-! ### Concavity on a segment from local support -/

/-- A continuous function on `[0, 1]` that at each interior point lies below a line touching it
there, locally, lies above its chord. -/
lemma chord_le_of_local_support {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hsup : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ℝ, ∀ᶠ t in 𝓝 p, f t ≤ f p + c * (t - p)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * f 0 + t * f 1 ≤ f t := by
  set g : ℝ → ℝ := fun t => f t - ((1 - t) * f 0 + t * f 1) with hg
  have hgc : ContinuousOn g (Set.Icc 0 1) := hf.sub (by fun_prop)
  have g0 : g 0 = 0 := by simp [hg]
  have g1 : g 1 = 0 := by simp [hg]
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, hlt⟩ := hcon
  have hg1 : g t1 < 0 := by simp only [hg]; linarith
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ hgc
  have hmin' : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x0 ≤ g x := fun x hx => isMinOn_iff.1 hmin x hx
  have hμneg : g x0 < 0 := lt_of_le_of_lt (hmin' t1 ht1) hg1
  have hclosed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' {g x0}) :=
    hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' {g x0}) :=
    IsCompact.of_isClosed_subset isCompact_Icc hclosed Set.inter_subset_left
  obtain ⟨p, ⟨hpI, hpμ⟩, hpleast⟩ := hcomp.exists_isLeast ⟨x0, hx0, rfl⟩
  have hgp : g p = g x0 := hpμ
  have hp0 : 0 < p := by
    rcases hpI.1.eq_or_lt with h0 | h0
    · exfalso; rw [← h0, g0] at hgp; linarith
    · exact h0
  have hp1 : p < 1 := by
    rcases hpI.2.eq_or_lt with h0 | h0
    · exfalso; rw [h0, g1] at hgp; linarith
    · exact h0
  obtain ⟨c, hc⟩ := hsup p ⟨hp0, hp1⟩
  have hev : ∀ᶠ t in 𝓝 p, g t ≤ g x0 + (c - (f 1 - f 0)) * (t - p) ∧ t ∈ Set.Ioo (0 : ℝ) 1 := by
    refine Filter.Eventually.and ?_ (Ioo_mem_nhds hp0 hp1)
    filter_upwards [hc] with t ht
    have hgp' : f p - ((1 - p) * f 0 + p * f 1) = g x0 := hgp
    simp only [hg]
    nlinarith [ht, hgp']
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hd1 : dist (p - ε / 2) p < ε := by
    rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith
  have hd2 : dist (p + ε / 2) p < ε := by
    rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith
  obtain ⟨b1, i1⟩ := hball hd1
  obtain ⟨b2, i2⟩ := hball hd2
  have m1 := hmin' (p - ε / 2) ⟨i1.1.le, i1.2.le⟩
  have m2 := hmin' (p + ε / 2) ⟨i2.1.le, i2.2.le⟩
  set k := c - (f 1 - f 0) with hk
  have hk1 : k ≤ 0 := by
    by_contra hpos
    push Not at hpos
    nlinarith
  have hk2 : 0 ≤ k := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hk0 : k = 0 := le_antisymm hk1 hk2
  have heq : g (p - ε / 2) = g x0 := by
    rw [hk0] at b1
    linarith
  have := hpleast ⟨⟨i1.1.le, i1.2.le⟩, heq⟩
  linarith

lemma lin_seg (v : Fin d → ℝ) (P Q : Space d) (t : ℝ) :
    ∑ j, v j * (P + t • (Q - P)) j = ∑ j, v j * P j + t * ∑ j, v j * (Q j - P j) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

lemma chord_le_of_segment_support (G : Space d → ℝ) (hG : Continuous G) (P Q : Space d)
    (hsup : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasLocalSupport G (P + p • (Q - P))) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * G P + t * G Q ≤ G (P + t • (Q - P)) := by
  have hcurve : Continuous fun t : ℝ => P + t • (Q - P) := by fun_prop
  have h0 : P + (0 : ℝ) • (Q - P) = P := by simp
  have h1 : P + (1 : ℝ) • (Q - P) = Q := by simp
  have key := chord_le_of_local_support (f := fun t => G (P + t • (Q - P)))
    (hG.comp hcurve).continuousOn (by
      intro p hp
      obtain ⟨α, v, heq, hle⟩ := hsup p hp
      refine ⟨∑ j, v j * (Q j - P j), ?_⟩
      have hev := (hcurve.tendsto p).eventually hle
      filter_upwards [hev] with t ht
      rw [lin_seg] at ht heq
      rw [heq]
      nlinarith [ht])
  intro t ht
  have := key t ht
  simp only [h0, h1] at this
  exact this

/-! ### Step 4: generic segments -/

lemma exists_mem_open_not_mem_of_countable {s : Set ℝ} (hs : s.Countable) {U : Set ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ x ∈ U, x ∉ s := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  by_contra hcon
  push Not at hcon
  have hsub : Set.Ioo (x - ε) (x + ε) ⊆ s := by
    intro y hy
    apply hcon
    apply hball
    rw [Real.ball_eq_Ioo]
    exact hy
  have := hs.mono hsub
  rw [Cardinal.Real.Ioo_countable_iff] at this
  linarith

/-- Step 4 of the paper: a segment in `B` is the limit of segments in `B` that meet no two of the
hyperplanes at the same point. -/
lemma exists_good_approx {h : ℝ} {B : Set (Space d)} (hBo : IsOpen B)
    {P Q : Space d} (hP : P ∈ B) (hQ : Q ∈ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ P' Q' : Space d, P' ∈ B ∧ Q' ∈ B ∧ dist P' P < ε ∧ dist Q' Q < ε ∧ GoodSeg h P' Q' := by
  classical
  -- first make every coordinate of the direction nonzero
  let ρ : Space d := WithLp.toLp 2 fun j => if Q j - P j = 0 then (1 : ℝ) else 0
  have hVo : IsOpen (B ∩ Metric.ball Q ε) := hBo.inter Metric.isOpen_ball
  have hQV : Q ∈ B ∩ Metric.ball Q ε := ⟨hQ, Metric.mem_ball_self hε⟩
  have hE' : ∀ᶠ η in 𝓝 (0 : ℝ), Q + η • ρ ∈ B ∩ Metric.ball Q ε := by
    have hc : Continuous fun η : ℝ => Q + η • ρ := by fun_prop
    have ht := hc.tendsto 0
    simp only [zero_smul, add_zero] at ht
    exact ht.eventually (hVo.mem_nhds hQV)
  obtain ⟨η, hη0, hηE⟩ := (dense_compl_singleton (0 : ℝ)).exists_mem_open isOpen_interior
    ⟨0, mem_interior_iff_mem_nhds.2 hE'⟩
  have hη : η ≠ 0 := hη0
  have hηE2 : η ∈ {η : ℝ | Q + η • ρ ∈ B ∩ Metric.ball Q ε} := interior_subset hηE
  have hQ1V : Q + η • ρ ∈ B ∩ Metric.ball Q ε := hηE2
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : Space d, Q1 = Q + η • ρ := ⟨_, rfl⟩
  rw [← hQ1] at hQ1V
  have hν : ∀ j, Q1 j - P j ≠ 0 := by
    intro j
    rw [hQ1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hj : Q j - P j = 0
    · have : ρ j = 1 := by simp [ρ, hj]
      rw [this]
      intro h0
      apply hη
      linarith
    · have : ρ j = 0 := by simp [ρ, hj]
      rw [this]
      intro h0
      apply hj
      linarith
  -- then translate generically
  obtain ⟨ν1, hν1⟩ : ∃ ν1 : Space d, ν1 = Q1 - P := ⟨_, rfl⟩
  have hν1j : ∀ j, ν1 j ≠ 0 := by
    intro j; rw [hν1]; simpa using hν j
  let w : Space d := WithLp.toLp 2 fun j => (((j : ℕ) : ℝ) + 1) * ν1 j
  let T : Fin d → ℤ → ℝ := fun j l => (h * ((l : ℝ) + 1 / 2) - P j) / ν1 j
  let Bad : Set ℝ := Set.range fun q : Fin d × Fin d × ℤ × ℤ =>
    (T q.1 q.2.2.1 - T q.2.1 q.2.2.2) / (((q.1 : ℕ) : ℝ) - ((q.2.1 : ℕ) : ℝ))
  have hBad : Bad.Countable := Set.countable_range _
  have hUo : IsOpen (B ∩ Metric.ball P ε) := hBo.inter Metric.isOpen_ball
  have hE : ∀ᶠ s in 𝓝 (0 : ℝ), (P + s • w ∈ B ∩ Metric.ball P ε) ∧
      (Q1 + s • w ∈ B ∩ Metric.ball Q ε) := by
    have c1 : Continuous fun s : ℝ => P + s • w := by fun_prop
    have c2 : Continuous fun s : ℝ => Q1 + s • w := by fun_prop
    have t1 := c1.tendsto 0
    have t2 := c2.tendsto 0
    simp only [zero_smul, add_zero] at t1 t2
    exact (t1.eventually (hUo.mem_nhds ⟨hP, Metric.mem_ball_self hε⟩)).and
      (t2.eventually (hVo.mem_nhds hQ1V))
  obtain ⟨s, hsU, hsBad⟩ := exists_mem_open_not_mem_of_countable hBad isOpen_interior
    ⟨0, mem_interior_iff_mem_nhds.2 hE⟩
  have hsE : s ∈ {s : ℝ | (P + s • w ∈ B ∩ Metric.ball P ε) ∧
      (Q1 + s • w ∈ B ∩ Metric.ball Q ε)} := interior_subset hsU
  obtain ⟨hs1, hs2⟩ := hsE
  refine ⟨P + s • w, Q1 + s • w, hs1.1, hs2.1, Metric.mem_ball.1 hs1.2, Metric.mem_ball.1 hs2.2, ?_⟩
  intro t i j ⟨l, hl⟩ ⟨l', hl'⟩
  by_contra hne
  apply hsBad
  have hd : Q1 + s • w - (P + s • w) = ν1 := by rw [hν1]; abel
  rw [hd] at hl hl'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hl hl'
  have hwi : w i = (((i : ℕ) : ℝ) + 1) * ν1 i := rfl
  have hwj : w j = (((j : ℕ) : ℝ) + 1) * ν1 j := rfl
  rw [hwi] at hl
  rw [hwj] at hl'
  have e1 : s * (((i : ℕ) : ℝ) + 1) + t = T i l :=
    eq_div_of_mul_eq (hν1j i) (by linarith)
  have e2 : s * (((j : ℕ) : ℝ) + 1) + t = T j l' :=
    eq_div_of_mul_eq (hν1j j) (by linarith)
  have hne' : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≠ 0 := by
    apply sub_ne_zero.2
    intro hc
    exact hne (Fin.ext (by exact_mod_cast hc))
  refine ⟨(i, j, l, l'), ?_⟩
  change (T i l - T j l') / (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) = s
  rw [div_eq_iff hne']
  linarith

end Concavity

open Concavity in
/-- **Lemma 9.8** (concavity of an infimal convolution), for an open convex set `B`. -/
theorem concaveOn_minCost_sub_halfDistSq_of_convex {d : ℕ} {h : ℝ} (hh : 0 < h)
    {S : Finset (Site d)} (hS : S.Nonempty) {ψ : Site d → ℤ} {B : Set (Space d)}
    (hBo : IsOpen B) (hBc : Convex ℝ B)
    (hB : ∀ X ∈ B, ∀ m, IsMinSite h S ψ X m →
      (∀ i, m + unitVec i ∈ S ∧ m - unitVec i ∈ S) ∧ 0 ≤ laplacian (allOpen d) ψ m) :
    ConcaveOn ℝ B (fun X => minCost h S hS ψ X - halfDistSq h X) := by
  set G : Space d → ℝ := fun X => minCost h S hS ψ X - halfDistSq h X with hGdef
  have hG : Continuous G := (continuous_minCost h S hS ψ).sub (continuous_halfDistSq h)
  have key : ∀ P ∈ B, ∀ Q ∈ B, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * G P + t * G Q ≤ G (P + t • (Q - P)) := by
    intro P hP Q hQ t ht
    by_contra hlt
    push Not at hlt
    let Φ : Space d × Space d → ℝ := fun z =>
      G (z.1 + t • (z.2 - z.1)) - ((1 - t) * G z.1 + t * G z.2)
    have hΦc : Continuous Φ := by
      have := hG
      fun_prop
    have hΦ : Φ (P, Q) < 0 := by simp only [Φ]; linarith
    have hev : ∀ᶠ z in 𝓝 (P, Q), Φ z < 0 :=
      hΦc.continuousAt.eventually_lt continuousAt_const hΦ
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
    obtain ⟨P', Q', hP', hQ', hdP, hdQ, hgood⟩ := exists_good_approx hBo hP hQ hδ
    have hz : (P', Q') ∈ Metric.ball (P, Q) δ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hdP hdQ
    have hneg : Φ (P', Q') < 0 := hball hz
    have hchord := chord_le_of_segment_support G hG P' Q' (fun p hp => by
      have hmem : P' + p • (Q' - P') ∈ B := by
        have : P' + p • (Q' - P') = (1 - p) • P' + p • Q' := by module
        rw [this]
        exact hBc hP' hQ' (sub_nonneg.2 hp.2.le) hp.1.le (by ring)
      exact exists_local_support hh hS hB hmem (fun i j hi hj => hgood p i j hi hj)) t ht
    simp only [Φ] at hneg
    linarith
  refine ⟨hBc, ?_⟩
  intro x hx y hy a b ha hb hab
  have e : a = 1 - b := by linarith
  have hxy : a • x + b • y = x + b • (y - x) := by rw [e]; module
  rw [hxy]
  simp only [smul_eq_mul]
  rw [e]
  exact key x hx y hy b ⟨hb, by linarith⟩

open Concavity in
/-- **Lemma 9.8** (concavity of an infimal convolution). Let `S ⊂ ℤ^d` be finite and nonempty,
`ψ : ℤ^d → ℤ` and `h > 0`. Let `B` be an open ball such that for every `X ∈ B`, every minimizer `m`
of `F_h(X)` has all its neighbors in `S` and satisfies `Δψ(m) ≤ 0`, that is,
`0 ≤ laplacian (allOpen d) ψ m`. Then `F_h - q_h` is concave on `B`. -/
theorem concaveOn_minCost_sub_halfDistSq {d : ℕ} {h : ℝ} (hh : 0 < h)
    {S : Finset (Site d)} (hS : S.Nonempty) {ψ : Site d → ℤ} (c : Space d) (r : ℝ)
    (hB : ∀ X ∈ Metric.ball c r, ∀ m, IsMinSite h S ψ X m →
      (∀ i, m + unitVec i ∈ S ∧ m - unitVec i ∈ S) ∧ 0 ≤ laplacian (allOpen d) ψ m) :
    ConcaveOn ℝ (Metric.ball c r) (fun X => minCost h S hS ψ X - halfDistSq h X) :=
  concaveOn_minCost_sub_halfDistSq_of_convex hh hS Metric.isOpen_ball (convex_ball c r) hB

end SandpileBall
