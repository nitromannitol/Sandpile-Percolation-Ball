import SandpilePercolationBall.Sandpile.Torsion

/-!
# Harmonic measure of a finite set

Let `D` be a finite set of vertices of the infinite cluster `V`. Its boundary `∂D`, in the code
`exitSet ω D`, is the set of vertices outside `D` joined to `D` by an open bond. The Dirichlet
problem for `Δ` on `D` with prescribed values on `∂D` has a unique solution, and a comparison
principle holds (`le_of_laplacian_le_of_le_on_exitSet`), a form of the maximum principle
`le_of_laplacian_nonpos`.

For `y ∈ ∂D`, `harmonicMeasure ω D x y` is the value at `x` of the function that is harmonic on
`D` and equal to the indicator of `y` off `D`. From `x ∈ D` it is a probability on `∂D`, and a
function harmonic on `D` is the average of its values on `∂D` against it. If `|Δ G| ≤ M` on `D`,
the average of `G` against the harmonic measure differs from `G x` by at most `M τ_D(x)`, where
`τ_D` is the torsion function of `D` (`abs_sum_harmonicMeasure_mul_sub_le`).
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d} {D : Finset (Site d)}

/-! ### The exit set -/

section ExitSet

open Classical in
/-- The boundary `∂D` of a finite set `D`: the vertices outside `D` joined to a vertex of `D` by
an open bond. -/
noncomputable def exitSet (ω : Config d) (D : Finset (Site d)) : Finset (Site d) :=
  (D.biUnion fun w => univ.image (fun i => w + unitVec i) ∪ univ.image (fun i => w - unitVec i))
    |>.filter fun z => z ∉ D ∧ ∃ w ∈ D, OpenAdj ω w z

/-- A vertex lies in the exit set of `D` when it lies outside `D` and is joined to a vertex of `D`
by an open bond. -/
theorem mem_exitSet {z : Site d} : z ∈ exitSet ω D ↔ z ∉ D ∧ ∃ w ∈ D, OpenAdj ω w z := by
  classical
  unfold exitSet
  rw [mem_filter, and_iff_right_iff_imp]
  rintro ⟨-, w, hw, hwz⟩
  refine mem_biUnion.2 ⟨w, hw, ?_⟩
  obtain ⟨i, rfl | rfl⟩ := hwz.exists_eq_add_or_eq_sub
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))

/-- A vertex of the exit set of `D` lies outside `D`. -/
theorem notMem_of_mem_exitSet {z : Site d} (hz : z ∈ exitSet ω D) : z ∉ D :=
  (mem_exitSet.1 hz).1

/-- An open neighbor of a vertex of `D` lying outside `D` belongs to the exit set. -/
theorem mem_exitSet_of_openAdj {w z : Site d} (hw : w ∈ D) (hwz : OpenAdj ω w z) (hz : z ∉ D) :
    z ∈ exitSet ω D :=
  mem_exitSet.2 ⟨hz, w, hw, hwz⟩

/-- The exit set of `D` is disjoint from `D`. -/
theorem disjoint_exitSet : Disjoint D (exitSet ω D) :=
  disjoint_right.2 fun _ hz => notMem_of_mem_exitSet hz

/-- The exit set of a set of vertices of the infinite cluster lies in the infinite cluster. -/
theorem coe_exitSet_subset_infiniteCluster (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) :
    (exitSet ω D : Set (Site d)) ⊆ infiniteCluster ω := by
  intro z hz
  obtain ⟨-, w, hw, hwz⟩ := mem_exitSet.1 hz
  have hr : (openGraph ω).Reachable w z := SimpleGraph.Adj.reachable hwz
  have hcl : cluster ω z = cluster ω w := by
    ext v
    exact ⟨fun hv => hr.trans hv, fun hv => hr.symm.trans hv⟩
  change (cluster ω z).Infinite
  rw [hcl]
  exact hD hw

end ExitSet

/-! ### Comparison on `D` with values on the exit set -/

section Comparison

/-- **Comparison principle.** If `Δ u ≥ Δ v` on `D` and `u ≤ v` on the exit set of `D`, then
`u ≤ v` on `D`. This is the maximum principle `le_of_laplacian_nonpos` for `u - v`. -/
theorem le_of_laplacian_le_of_le_on_exitSet (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {u v : Site d → ℝ} (hL : ∀ z ∈ D, laplacian ω u z ≤ laplacian ω v z)
    (hb : ∀ z ∈ exitSet ω D, u z ≤ v z) {x : Site d} (hx : x ∈ D) : u x ≤ v x := by
  have h := le_of_laplacian_nonpos hD (f := fun z => u z - v z) (M := 0)
    (fun z hz => by rw [laplacian_sub_apply]; exact sub_nonpos.2 (hL z hz))
    (fun w hw z hwz hz => sub_nonpos.2 (hb z (mem_exitSet_of_openAdj hw hwz hz))) hx
  exact sub_nonpos.1 h

/-- **Uniqueness for the Dirichlet problem.** Two functions with the same Laplacian on `D` that
agree on the exit set of `D` agree on `D`. -/
theorem eq_of_laplacian_eq_of_eq_on_exitSet (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {u v : Site d → ℝ} (hL : ∀ z ∈ D, laplacian ω u z = laplacian ω v z)
    (hb : ∀ z ∈ exitSet ω D, u z = v z) {x : Site d} (hx : x ∈ D) : u x = v x :=
  le_antisymm
    (le_of_laplacian_le_of_le_on_exitSet hD (fun z hz => (hL z hz).le) (fun z hz => (hb z hz).le)
      hx)
    (le_of_laplacian_le_of_le_on_exitSet hD (fun z hz => (hL z hz).ge) (fun z hz => (hb z hz).ge)
      hx)

/-- **Existence for the Dirichlet problem.** Every function `b` agrees off `D` with a function
harmonic on `D`. -/
theorem exists_harmonic_eq_off (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (b : Site d → ℝ) :
    ∃ u : Site d → ℝ, (∀ z, z ∉ D → u z = b z) ∧ ∀ z ∈ D, laplacian ω u z = 0 := by
  classical
  set b₀ : Site d → ℝ := fun z => if z ∈ D then 0 else b z with hb₀
  obtain ⟨f, hf, hLf⟩ := exists_laplacian_eq hD fun z => -laplacian ω b₀ z
  refine ⟨fun z => f z + b₀ z, fun z hz => ?_, fun z hz => ?_⟩
  · simp only [hf z hz, hb₀, hz, ↓reduceIte, zero_add]
  · rw [laplacian_add_apply, hLf z hz, neg_add_cancel]

end Comparison

/-! ### The harmonic measure -/

section HarmonicMeasure

open Classical in
/-- The function equal to `b` off `D` and harmonic on `D`, when there is one, and `b` otherwise. -/
private noncomputable def harmonicExt (ω : Config d) (D : Finset (Site d)) (b : Site d → ℝ) :
    Site d → ℝ :=
  if h : ∃ u : Site d → ℝ, (∀ z, z ∉ D → u z = b z) ∧ ∀ z ∈ D, laplacian ω u z = 0 then
    h.choose
  else b

private theorem harmonicExt_of_notMem (b : Site d → ℝ) {z : Site d} (hz : z ∉ D) :
    harmonicExt ω D b z = b z := by
  unfold harmonicExt
  split_ifs with h
  · exact h.choose_spec.1 z hz
  · rfl

private theorem laplacian_harmonicExt (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (b : Site d → ℝ) {z : Site d} (hz : z ∈ D) : laplacian ω (harmonicExt ω D b) z = 0 := by
  have h := exists_harmonic_eq_off hD b
  unfold harmonicExt
  split_ifs
  exact h.choose_spec.2 z hz

open Classical in
/-- The **harmonic measure** of `D` seen from `x`. For `y` in the exit set of `D`,
`harmonicMeasure ω D x y` is the value at `x` of the function harmonic on `D` and equal off `D`
to the indicator of `y`. For `y` outside the exit set it is `0`. -/
noncomputable def harmonicMeasure (ω : Config d) (D : Finset (Site d)) (x y : Site d) : ℝ :=
  if y ∈ exitSet ω D then harmonicExt ω D (fun z => if z = y then 1 else 0) x else 0

/-- The harmonic measure vanishes outside the exit set. -/
theorem harmonicMeasure_of_notMem_exitSet {x y : Site d} (hy : y ∉ exitSet ω D) :
    harmonicMeasure ω D x y = 0 := by
  simp [harmonicMeasure, hy]

/-- Off `D`, the harmonic measure seen from `x` is the point mass at `x` if `x` lies in the exit
set, and zero otherwise. -/
theorem harmonicMeasure_of_notMem {x y : Site d} (hx : x ∉ D) :
    harmonicMeasure ω D x y = if x = y ∧ y ∈ exitSet ω D then 1 else 0 := by
  unfold harmonicMeasure
  rw [harmonicExt_of_notMem _ hx]
  by_cases hy : y ∈ exitSet ω D <;> simp [hy]

/-- From a vertex of the exit set, the harmonic measure has mass one at that vertex. -/
theorem harmonicMeasure_self {x : Site d} (hx : x ∈ exitSet ω D) :
    harmonicMeasure ω D x x = 1 := by
  simp [harmonicMeasure_of_notMem (notMem_of_mem_exitSet hx), hx]

/-- Off `D`, the harmonic measure seen from `x` vanishes at every vertex other than `x`. -/
theorem harmonicMeasure_of_notMem_of_ne {x y : Site d} (hx : x ∉ D) (hxy : x ≠ y) :
    harmonicMeasure ω D x y = 0 := by
  simp [harmonicMeasure_of_notMem hx, hxy]

/-- The harmonic measure of a vertex `y` is a harmonic function of the starting point on `D`. -/
theorem laplacian_harmonicMeasure (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (y : Site d)
    {x : Site d} (hx : x ∈ D) : laplacian ω (fun z => harmonicMeasure ω D z y) x = 0 := by
  by_cases hy : y ∈ exitSet ω D
  · simp only [harmonicMeasure, hy, ↓reduceIte]
    exact laplacian_harmonicExt hD _ hx
  · simp only [harmonicMeasure, hy, ↓reduceIte]
    exact laplacian_const ω 0 x

/-- Off `D`, the average of `b` against the harmonic measure is `b x` on the exit set and zero
elsewhere. -/
theorem sum_harmonicMeasure_mul_of_notMem {x : Site d} (hx : x ∉ D) (b : Site d → ℝ) :
    ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y * b y = if x ∈ exitSet ω D then b x else 0 := by
  rw [← sum_ite_eq (exitSet ω D) x b]
  refine sum_congr rfl fun y hy => ?_
  rw [harmonicMeasure_of_notMem hx]
  by_cases hxy : x = y <;> simp [hxy, hy]

/-- Off `D`, the total mass of the harmonic measure is `1` on the exit set and `0` elsewhere. -/
theorem sum_harmonicMeasure_of_notMem {x : Site d} (hx : x ∉ D) :
    ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y = if x ∈ exitSet ω D then 1 else 0 := by
  simpa using sum_harmonicMeasure_mul_of_notMem (ω := ω) hx fun _ => 1

/-- The average of `b` against the harmonic measure is a harmonic function of the starting point
on `D`. -/
theorem laplacian_sum_harmonicMeasure_mul (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (b : Site d → ℝ) {x : Site d} (hx : x ∈ D) :
    laplacian ω (fun z => ∑ y ∈ exitSet ω D, harmonicMeasure ω D z y * b y) x = 0 := by
  rw [laplacian_finset_sum_apply]
  refine sum_eq_zero fun y _ => ?_
  rw [laplacian_mul_const_apply, laplacian_harmonicMeasure hD y hx, zero_mul]

/-- A function `u` harmonic on `D` and equal to `b` on the exit set of `D` is, on `D`, the average
of `b` against the harmonic measure. -/
theorem eq_sum_harmonicMeasure_mul (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {u b : Site d → ℝ} (hu : ∀ z ∈ D, laplacian ω u z = 0) (hub : ∀ z ∈ exitSet ω D, u z = b z)
    {x : Site d} (hx : x ∈ D) : u x = ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y * b y :=
  eq_of_laplacian_eq_of_eq_on_exitSet hD (v := fun z => ∑ y ∈ exitSet ω D,
      harmonicMeasure ω D z y * b y)
    (fun z hz => by rw [hu z hz, laplacian_sum_harmonicMeasure_mul hD b hz])
    (fun z hz => by
      simp only [sum_harmonicMeasure_mul_of_notMem (notMem_of_mem_exitSet hz), hz, ↓reduceIte,
        hub z hz])
    hx

/-- A function harmonic on `D` is, at every vertex of `D`, the average of its values on the exit
set against the harmonic measure. -/
theorem eq_sum_harmonicMeasure_of_harmonic (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {h : Site d → ℝ} (hh : ∀ z ∈ D, laplacian ω h z = 0) {x : Site d} (hx : x ∈ D) :
    h x = ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y * h y :=
  eq_sum_harmonicMeasure_mul hD hh (fun _ _ => rfl) hx

/-- From a vertex of `D`, the harmonic measure has total mass one. -/
theorem sum_harmonicMeasure (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {x : Site d}
    (hx : x ∈ D) : ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y = 1 := by
  simpa using (eq_sum_harmonicMeasure_of_harmonic hD (h := fun _ => 1)
    (fun z _ => laplacian_const ω 1 z) hx).symm

/-- The harmonic measure is nonnegative. -/
theorem harmonicMeasure_nonneg (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (x y : Site d) :
    0 ≤ harmonicMeasure ω D x y := by
  by_cases hx : x ∈ D
  · refine le_of_laplacian_le_of_le_on_exitSet hD (u := fun _ => 0)
      (v := fun z => harmonicMeasure ω D z y)
      (fun z hz => by rw [laplacian_const, laplacian_harmonicMeasure hD y hz]) (fun z hz => ?_) hx
    rw [harmonicMeasure_of_notMem (notMem_of_mem_exitSet hz)]
    split_ifs <;> norm_num
  · rw [harmonicMeasure_of_notMem hx]
    split_ifs <;> norm_num

/-- The harmonic measure is at most one. -/
theorem harmonicMeasure_le_one (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (x y : Site d) :
    harmonicMeasure ω D x y ≤ 1 := by
  by_cases hx : x ∈ D
  · by_cases hy : y ∈ exitSet ω D
    · rw [← sum_harmonicMeasure hD hx]
      exact single_le_sum (fun z _ => harmonicMeasure_nonneg hD x z) hy
    · rw [harmonicMeasure_of_notMem_exitSet hy]
      exact zero_le_one
  · rw [harmonicMeasure_of_notMem hx]
    split_ifs <;> norm_num

end HarmonicMeasure

/-! ### Functions with bounded Laplacian -/

section Bounds

/-- Let `f` vanish off `D` with `Δ f = Δ G` on `D`. Then on `D` the average of `G` against the
harmonic measure is `G x - f x`. -/
theorem sum_harmonicMeasure_mul_eq_sub (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {G f : Site d → ℝ} (hf : ∀ z, z ∉ D → f z = 0)
    (hfG : ∀ z ∈ D, laplacian ω f z = laplacian ω G z) {x : Site d} (hx : x ∈ D) :
    ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y * G y = G x - f x :=
  (eq_sum_harmonicMeasure_mul hD (u := fun z => G z - f z)
    (fun z hz => by rw [laplacian_sub_apply, hfG z hz, sub_self])
    (fun z hz => by rw [hf z (notMem_of_mem_exitSet hz), sub_zero]) hx).symm

/-- If `Δ G ≤ M` on `D`, then on `D` the average of `G` against the harmonic measure is at most
`G x + M τ_D(x)`. -/
theorem sum_harmonicMeasure_mul_le_of_neg_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {G : Site d → ℝ} {M : ℝ} (hG : ∀ z ∈ D, -M ≤ laplacian ω G z) {x : Site d} (hx : x ∈ D) :
    ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y * G y ≤ G x + M * torsion ω D x :=
  le_of_laplacian_le_of_le_on_exitSet hD
    (u := fun z => ∑ y ∈ exitSet ω D, harmonicMeasure ω D z y * G y)
    (v := fun z => G z + M * torsion ω D z)
    (fun z hz => by
      rw [laplacian_sum_harmonicMeasure_mul hD G hz, laplacian_add_apply,
        laplacian_const_mul_apply, laplacian_torsion hD hz, mul_one]
      linarith [hG z hz])
    (fun z hz => by
      have hzD := notMem_of_mem_exitSet hz
      simp only [sum_harmonicMeasure_mul_of_notMem hzD, hz, ↓reduceIte,
        torsion_eq_zero_of_notMem hzD, mul_zero, add_zero, le_refl])
    hx

/-- If `Δ G ≥ -M` on `D`, then on `D` the average of `G` against the harmonic measure is at least
`G x - M τ_D(x)`. -/
theorem le_sum_harmonicMeasure_mul_of_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {G : Site d → ℝ} {M : ℝ} (hG : ∀ z ∈ D, laplacian ω G z ≤ M) {x : Site d} (hx : x ∈ D) :
    G x - M * torsion ω D x ≤ ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y * G y :=
  le_of_laplacian_le_of_le_on_exitSet hD
    (u := fun z => G z - M * torsion ω D z)
    (v := fun z => ∑ y ∈ exitSet ω D, harmonicMeasure ω D z y * G y)
    (fun z hz => by
      rw [laplacian_sum_harmonicMeasure_mul hD G hz, laplacian_sub_apply,
        laplacian_const_mul_apply, laplacian_torsion hD hz, mul_one]
      linarith [hG z hz])
    (fun z hz => by
      have hzD := notMem_of_mem_exitSet hz
      simp only [sum_harmonicMeasure_mul_of_notMem hzD, hz, ↓reduceIte,
        torsion_eq_zero_of_notMem hzD, mul_zero, sub_zero, le_refl])
    hx

/-- If `|Δ G| ≤ M` on `D`, then on `D` the average of `G` against the harmonic measure is at most
`G x + M τ_D(x)`. -/
theorem sum_harmonicMeasure_mul_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {G : Site d → ℝ} {M : ℝ} (hG : ∀ z ∈ D, |laplacian ω G z| ≤ M) {x : Site d} (hx : x ∈ D) :
    ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y * G y ≤ G x + M * torsion ω D x :=
  sum_harmonicMeasure_mul_le_of_neg_le hD (fun z hz => (abs_le.1 (hG z hz)).1) hx

/-- If `|Δ G| ≤ M` on `D`, then on `D` the average of `G` against the harmonic measure is at least
`G x - M τ_D(x)`. -/
theorem le_sum_harmonicMeasure_mul (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {G : Site d → ℝ} {M : ℝ} (hG : ∀ z ∈ D, |laplacian ω G z| ≤ M) {x : Site d} (hx : x ∈ D) :
    G x - M * torsion ω D x ≤ ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y * G y :=
  le_sum_harmonicMeasure_mul_of_le hD (fun z hz => (abs_le.1 (hG z hz)).2) hx

/-- If `|Δ G| ≤ M` on `D`, then on `D` the average of `G` against the harmonic measure differs from
`G x` by at most `M τ_D(x)`. -/
theorem abs_sum_harmonicMeasure_mul_sub_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {G : Site d → ℝ} {M : ℝ} (hG : ∀ z ∈ D, |laplacian ω G z| ≤ M) {x : Site d} (hx : x ∈ D) :
    |∑ y ∈ exitSet ω D, harmonicMeasure ω D x y * G y - G x| ≤ M * torsion ω D x := by
  have h₁ := sum_harmonicMeasure_mul_le hD hG hx
  have h₂ := le_sum_harmonicMeasure_mul hD hG hx
  rw [abs_le]
  constructor <;> linarith

end Bounds

end SandpileBall
