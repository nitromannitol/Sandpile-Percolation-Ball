import SandpilePercolationBall.Green.Asymptotics
import SandpilePercolationBall.Lifts.Energy
import SandpilePercolationBall.Sandpile.HarmonicMeasureBall

/-!
# Symmetry of the normalized Green function

Let `g` be the Green function of the infinite cluster `V` normalized at infinity by `Γ`
(`IsNormalizedGreenFunction`). We show that `g` is symmetric on `V`, in dimension `d ≥ 2`.

*Killed potentials.* On a finite set `D ⊆ V`, the *killed potential* `G_D f` of a charge `f`
vanishes off `D` and has Laplacian `f` on `D`. The Laplacian with zero exterior values is a
symmetric operator: `∑_D u · L v = ∑_D v · L u` for `u`, `v` vanishing off `D`, since both sides
are the bond form of `u` and `v` (summation by parts). Hence `⟨h, G_D f⟩ = ⟨f, G_D h⟩` on `D`,
and the killed Green function is symmetric.

*Convergence.* If `L F = f` on `V` and `F → 0` at infinity along `V`, then `F - G_D f` is
harmonic on `D` and equals `F` on the exit set of `D`, so by the maximum principle it is at most
`sup |F|` over the exit set. Along the balls of `V` this tends to zero, and `G_D f → F`.

*Reciprocity.* If moreover `L H = h` on `V` and `H → 0` at infinity, with `f`, `h` finitely
supported in `V`, then `⟨h, F⟩ = ⟨f, H⟩` as the limit of `⟨h, G_D f⟩ = ⟨f, G_D h⟩`.

*Dipoles.* For `d ≥ 2`, the potential `g(·, x) - g(·, x')` of the dipole `δ_x - δ_{x'}` tends to
zero at infinity, since `Γ(|z - x|) - Γ(|z - x'|) → 0`. Reciprocity for dipoles says that the
skew part `s(x, y) = g(x, y) - g(y, x)` satisfies `s(x, y) = s(x, z) - s(y, z)` for all `z ∈ V`.

*Symmetry.* If also `g(x, z) - Γ(|x - z|) → 0` as the pole `z` goes to infinity, then
`s(x, z) → 0` as `z → ∞`, so `s(x, y) = 0`. This convergence in the pole follows from the bound
`(dg)` of `HasGreenAsymptotics`, as soon as the thresholds `T(z)` are sublinear in `|z|`, which is
the case when they are polylogarithmic in boxes. In particular, almost surely every normalized
Green function is symmetric.

## Main definitions

* `killedPotential ω D f`: the killed potential of `f` on `D`.
* `killedGreen ω D x y`: the killed Green function of `D`.

## Main statements

* `sum_mul_laplacian_comm`, `sum_mul_killedPotential_comm`, `killedGreen_comm`: symmetry of the
  killed Laplacian, of killed potentials and of the killed Green function.
* `abs_sub_killedPotential_le`, `tendsto_killedPotential_clusterBall`: killed potentials converge
  to potentials vanishing at infinity.
* `sum_mul_eq_sum_mul_of_tendsto_zero`: reciprocity for potentials vanishing at infinity.
* `IsNormalizedGreenFunction.dipole_symm`: reciprocity for dipoles.
* `IsNormalizedGreenFunction.symm`: `g(x, y) = g(y, x)` on `V`, given the normalization at
  infinity in the pole.
* `HasGreenAsymptotics.tendsto_pole`, `eventually_le_dist_of_le_log_rpow`: the normalization in
  the pole from `(dg)` with polylogarithmic thresholds.
* `IsNormalizedGreenFunction.symm_of_hasGreenAsymptotics`, `ae_isNormalizedGreenFunction_symm`:
  symmetry under `(dg)` with polylogarithmic thresholds, and almost surely.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Killed potentials on a finite set -/

section Killed

variable {D : Finset (Site d)}

/-- **Symmetry of the killed Laplacian.** For real functions `u` and `v` vanishing off a finite
set `D`, `∑_{z ∈ D} u z · L v z = ∑_{z ∈ D} v z · L u z`. Both sides are the bond form of `u` and
`v` over the open bonds with lower endpoint in `D` or in its exit set. -/
theorem sum_mul_laplacian_comm {u v : Site d → ℝ} (hu : ∀ x, x ∉ D → u x = 0)
    (hv : ∀ x, x ∉ D → v x = 0) :
    ∑ z ∈ D, u z * laplacian ω v z = ∑ z ∈ D, v z * laplacian ω u z := by
  set A := D ∪ exitSet ω D
  have hDA : D ⊆ A := Finset.subset_union_left
  -- The lower endpoint of an open bond whose upper endpoint lies in `D` lies in `A`.
  have hA : ∀ w : Site d → ℝ, (∀ x, x ∉ D → w x = 0) →
      ∀ x i, ω (x, i) = true → w (x + unitVec i) ≠ 0 → x ∈ A := by
    intro w hw x i hω hne
    have hxi : x + unitVec i ∈ D := by
      by_contra h
      exact hne (hw _ h)
    by_cases hx : x ∈ D
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (mem_exitSet_of_openAdj hxi ⟨i, Or.inr ⟨rfl, hω⟩⟩ hx)
  have hsum : ∀ w w' : Site d → ℝ, (∀ x, x ∉ D → w x = 0) →
      ∑ z ∈ D, w z * laplacian ω w' z = bondForm ω A w w' := by
    intro w w' hw
    rw [← sum_mul_laplacian_eq_bondForm (fun x hx => hw x fun h => hx (hDA h)) (hA w hw) w']
    exact Finset.sum_subset hDA fun z _ hz => by rw [hw z hz, zero_mul]
  rw [hsum u v hu, hsum v u hv, bondForm_comm]

open Classical in
/-- The killed potential of a charge `f` on a finite set `D`: the real function vanishing off
`D` whose Laplacian equals `f` on `D`. When `D` is a set of sites of the infinite cluster, this
function exists and is unique (`laplacian_killedPotential`, `eq_killedPotential`); otherwise the
definition returns `0` if there is no such function. -/
noncomputable def killedPotential (ω : Config d) (D : Finset (Site d)) (f : Site d → ℝ) :
    Site d → ℝ :=
  if h : ∃ u : Site d → ℝ, (∀ x, x ∉ D → u x = 0) ∧ ∀ x ∈ D, laplacian ω u x = f x then
    h.choose
  else 0

/-- The killed potential vanishes off `D`. -/
theorem killedPotential_eq_zero_of_notMem (f : Site d → ℝ) {x : Site d} (hx : x ∉ D) :
    killedPotential ω D f x = 0 := by
  unfold killedPotential
  split_ifs with h
  · exact h.choose_spec.1 x hx
  · rfl

/-- The Laplacian of the killed potential of `f` on `D` is `f` on `D`. -/
theorem laplacian_killedPotential (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (f : Site d → ℝ) {x : Site d} (hx : x ∈ D) :
    laplacian ω (killedPotential ω D f) x = f x := by
  have h : ∃ u : Site d → ℝ, (∀ x, x ∉ D → u x = 0) ∧ ∀ x ∈ D, laplacian ω u x = f x :=
    exists_laplacian_eq hD f
  unfold killedPotential
  split_ifs
  exact h.choose_spec.2 x hx

/-- **Characterization of the killed potential.** A real function vanishing off `D` whose
Laplacian is `f` on `D` is the killed potential of `f` on `D`. -/
theorem eq_killedPotential (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hu : ∀ x, x ∉ D → u x = 0) (hL : ∀ x ∈ D, laplacian ω u x = f x) :
    u = killedPotential ω D f :=
  eq_of_laplacian_eq hD hu (fun _ hx => killedPotential_eq_zero_of_notMem f hx)
    fun x hx => by rw [hL x hx, laplacian_killedPotential hD f hx]

/-- **Reciprocity for killed potentials.** On a finite set `D` of sites of the infinite cluster,
`∑_{z ∈ D} h z · G_D f z = ∑_{z ∈ D} f z · G_D h z`. -/
theorem sum_mul_killedPotential_comm (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (f h : Site d → ℝ) :
    ∑ z ∈ D, h z * killedPotential ω D f z = ∑ z ∈ D, f z * killedPotential ω D h z := by
  calc ∑ z ∈ D, h z * killedPotential ω D f z
      = ∑ z ∈ D, killedPotential ω D f z * laplacian ω (killedPotential ω D h) z :=
        Finset.sum_congr rfl fun z hz => by rw [laplacian_killedPotential hD h hz, mul_comm]
    _ = ∑ z ∈ D, killedPotential ω D h z * laplacian ω (killedPotential ω D f) z :=
        sum_mul_laplacian_comm (fun _ hx => killedPotential_eq_zero_of_notMem f hx)
          (fun _ hx => killedPotential_eq_zero_of_notMem h hx)
    _ = ∑ z ∈ D, f z * killedPotential ω D h z :=
        Finset.sum_congr rfl fun z hz => by rw [laplacian_killedPotential hD f hz, mul_comm]

/-- The killed Green function of a finite set `D`: `killedGreen ω D x y` is the value at `x` of
the killed potential on `D` of the unit charge at `y`. -/
noncomputable def killedGreen (ω : Config d) (D : Finset (Site d)) (x y : Site d) : ℝ :=
  killedPotential ω D (fun z => if z = y then 1 else 0) x

/-- **Symmetry of the killed Green function.** On a finite set `D` of sites of the infinite
cluster, `killedGreen ω D x y = killedGreen ω D y x`. -/
theorem killedGreen_comm (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (x y : Site d) :
    killedGreen ω D x y = killedGreen ω D y x := by
  have hsum : ∀ (w : Site d → ℝ) (b : Site d), (∀ z, z ∉ D → w z = 0) →
      ∑ z ∈ D, (if z = b then 1 else 0) * w z = w b := by
    intro w b hw
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · exact (hw b hb).symm
  have h := sum_mul_killedPotential_comm hD (fun z => if z = y then 1 else 0)
    (fun z => if z = x then 1 else 0)
  unfold killedGreen
  rwa [hsum _ x fun z hz => killedPotential_eq_zero_of_notMem _ hz,
    hsum _ y fun z hz => killedPotential_eq_zero_of_notMem _ hz] at h

/-- **Approximation by killed potentials.** Let `D` be a finite set of sites of the infinite
cluster, and `F` a function with `L F = f` on `D` and `|F| ≤ M` on the exit set of `D`. Then the
killed potential of `f` on `D` lies within `M` of `F` on `D`: the difference is harmonic on `D`
and equals `F` on the exit set. -/
theorem abs_sub_killedPotential_le (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {f F : Site d → ℝ} {M : ℝ} (hF : ∀ z ∈ D, laplacian ω F z = f z)
    (hM : ∀ z ∈ exitSet ω D, |F z| ≤ M) {x : Site d} (hx : x ∈ D) :
    |F x - killedPotential ω D f x| ≤ M := by
  have hb : ∀ w ∈ D, ∀ z, OpenAdj ω w z → z ∉ D → |F z - killedPotential ω D f z| ≤ M := by
    intro w hw z hwz hz
    rw [killedPotential_eq_zero_of_notMem f hz, sub_zero]
    exact hM z (mem_exitSet_of_openAdj hw hwz hz)
  set u := killedPotential ω D f
  have hL : ∀ z ∈ D, laplacian ω (fun w => F w - u w) z = 0 := fun z hz => by
    rw [laplacian_sub_apply, hF z hz, laplacian_killedPotential hD f hz, sub_self]
  have hL' : ∀ z ∈ D, laplacian ω (fun w => u w - F w) z = 0 := fun z hz => by
    rw [laplacian_sub_apply, hF z hz, laplacian_killedPotential hD f hz, sub_self]
  have h₁ := le_of_laplacian_nonpos hD (f := fun w => F w - u w) (M := M)
    (fun z hz => (hL z hz).le) (fun w hw z hwz hz => (abs_le.1 (hb w hw z hwz hz)).2) hx
  have h₂ := le_of_laplacian_nonpos hD (f := fun w => u w - F w) (M := M)
    (fun z hz => (hL' z hz).le)
    (fun w hw z hwz hz => by linarith [(abs_le.1 (hb w hw z hwz hz)).1]) hx
  exact abs_le.2 ⟨by linarith, h₁⟩

end Killed

/-! ### Potentials vanishing at infinity -/

section Reciprocity

/-- A property holding at all but finitely many sites of the infinite cluster holds at all its
sites beyond some distance from a given site. -/
lemma exists_forall_le_dist_of_eventually {P : infiniteCluster ω → Prop}
    (h : ∀ᶠ z in cofinite, P z) (o : Site d) :
    ∃ R : ℝ, ∀ z : infiniteCluster ω,
      R ≤ dist (toEuclidean (z : Site d)) (toEuclidean o) → P z := by
  rw [eventually_cofinite] at h
  obtain ⟨M, hM⟩ := (h.image fun z : infiniteCluster ω =>
    dist (toEuclidean (z : Site d)) (toEuclidean o)).bddAbove
  refine ⟨M + 1, fun z hz => ?_⟩
  by_contra hP
  have := hM ⟨z, hP, rfl⟩
  linarith

/-- **Convergence of killed potentials.** Let `L F = f` on the infinite cluster, with `F → 0` at
infinity along the infinite cluster. Then at every site of the infinite cluster, the killed
potentials of `f` on the balls of the infinite cluster about any center converge to `F` as the
radius tends to infinity. -/
theorem tendsto_killedPotential_clusterBall {f F : Site d → ℝ}
    (hF : ∀ z ∈ infiniteCluster ω, laplacian ω F z = f z)
    (hF0 : Tendsto (fun z : infiniteCluster ω => F z) cofinite (𝓝 0)) (o : Site d)
    {x : Site d} (hx : x ∈ infiniteCluster ω) :
    Tendsto (fun R : ℝ => killedPotential ω (clusterBall ω o R) f x) atTop (𝓝 (F x)) := by
  have habs : Tendsto (fun z : infiniteCluster ω => |F z|) cofinite (𝓝 0) := by
    simpa only [abs_zero] using hF0.abs
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := exists_forall_le_dist_of_eventually
    (habs.eventually (gt_mem_nhds (half_pos hε))) o
  refine ⟨max R₀ (dist (toEuclidean x) (toEuclidean o) + 1), fun R hR => ?_⟩
  have hR₀R : R₀ ≤ R := (le_max_left _ _).trans hR
  have hxD : x ∈ clusterBall ω o R :=
    mem_clusterBall.2 ⟨hx, by linarith [(le_max_right R₀ _).trans hR]⟩
  have key := abs_sub_killedPotential_le (coe_clusterBall_subset o R) (M := ε / 2)
    (fun z hz => hF z (mem_clusterBall.1 hz).1) (fun z hz => ?_) hxD
  · rw [dist_comm, Real.dist_eq]
    linarith
  · have hzV := coe_exitSet_subset_infiniteCluster (coe_clusterBall_subset o R) hz
    exact (hR₀ ⟨z, hzV⟩ (hR₀R.trans (le_dist_of_mem_exitSet_clusterBall hz))).le

/-- **Reciprocity.** Let `f` and `h` vanish off a finite set `S` of sites of the infinite
cluster, and let `F`, `H` satisfy `L F = f`, `L H = h` on the infinite cluster and tend to zero
at infinity along it. Then `∑_{z ∈ S} h z · F z = ∑_{z ∈ S} f z · H z`. Both sides are limits of
the corresponding pairings of killed potentials on balls, which agree. -/
theorem sum_mul_eq_sum_mul_of_tendsto_zero {S : Finset (Site d)}
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f h F H : Site d → ℝ}
    (hf : ∀ z, z ∉ S → f z = 0) (hh : ∀ z, z ∉ S → h z = 0)
    (hF : ∀ z ∈ infiniteCluster ω, laplacian ω F z = f z)
    (hH : ∀ z ∈ infiniteCluster ω, laplacian ω H z = h z)
    (hF0 : Tendsto (fun z : infiniteCluster ω => F z) cofinite (𝓝 0))
    (hH0 : Tendsto (fun z : infiniteCluster ω => H z) cofinite (𝓝 0)) :
    ∑ z ∈ S, h z * F z = ∑ z ∈ S, f z * H z := by
  have hlim₁ : Tendsto (fun R : ℝ => ∑ z ∈ S, h z * killedPotential ω (clusterBall ω 0 R) f z)
      atTop (𝓝 (∑ z ∈ S, h z * F z)) :=
    tendsto_finsetSum _ fun z hz =>
      (tendsto_killedPotential_clusterBall hF hF0 0 (hS hz)).const_mul (h z)
  have hlim₂ : Tendsto (fun R : ℝ => ∑ z ∈ S, f z * killedPotential ω (clusterBall ω 0 R) h z)
      atTop (𝓝 (∑ z ∈ S, f z * H z)) :=
    tendsto_finsetSum _ fun z hz =>
      (tendsto_killedPotential_clusterBall hH hH0 0 (hS hz)).const_mul (f z)
  -- For large radii the ball contains `S`.
  have hball : ∀ᶠ R : ℝ in atTop, S ⊆ clusterBall ω 0 R := by
    have : ∀ z ∈ S, ∀ᶠ R : ℝ in atTop, z ∈ clusterBall ω 0 R := fun z hz =>
      (eventually_gt_atTop (dist (toEuclidean z) (toEuclidean 0))).mono fun R hR =>
        mem_clusterBall.2 ⟨hS hz, hR⟩
    exact ((eventually_all_finset S).2 this).mono fun R hR z hz => hR z hz
  refine tendsto_nhds_unique (hlim₁.congr' (hball.mono fun R hR => ?_)) hlim₂
  rw [Finset.sum_subset hR fun z _ hz => by rw [hh z hz, zero_mul],
    sum_mul_killedPotential_comm (coe_clusterBall_subset 0 R),
    ← Finset.sum_subset hR fun z _ hz => by rw [hf z hz, zero_mul]]

end Reciprocity

/-! ### Dipoles -/

section Dipole

variable {a : ℝ} {g : Site d → Site d → ℝ}

/-- The potential `g(·, x) - g(·, x')` of a dipole tends to zero at infinity along the infinite
cluster, in dimension `d ≥ 2`. -/
theorem IsNormalizedGreenFunction.tendsto_sub (hd : 2 ≤ d)
    (hg : IsNormalizedGreenFunction d a ω g) {x x' : Site d} (hx : x ∈ infiniteCluster ω)
    (hx' : x' ∈ infiniteCluster ω) :
    Tendsto (fun z : infiniteCluster ω => g z x - g z x') cofinite (𝓝 0) := by
  have h := ((hg x hx).2.sub (hg x' hx').2).add (tendsto_fundamentalSolution_dist_sub hd a ω x x')
  rw [sub_zero, add_zero] at h
  exact h.congr fun z => by ring

/-- **Reciprocity for dipoles.** In dimension `d ≥ 2`, for sites `x, x', y, y'` of the infinite
cluster, `⟨δ_y - δ_{y'}, g (δ_x - δ_{x'})⟩ = ⟨δ_x - δ_{x'}, g (δ_y - δ_{y'})⟩`. -/
theorem IsNormalizedGreenFunction.dipole_symm (hd : 2 ≤ d)
    (hg : IsNormalizedGreenFunction d a ω g) {x x' y y' : Site d}
    (hx : x ∈ infiniteCluster ω) (hx' : x' ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω)
    (hy' : y' ∈ infiniteCluster ω) :
    g y x - g y x' - (g y' x - g y' x') = g x y - g x y' - (g x' y - g x' y') := by
  set S : Finset (Site d) := {x, x', y, y'}
  have hS : (S : Set (Site d)) ⊆ infiniteCluster ω := by
    intro z hz
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hxS : x ∈ S := by simp [S]
  have hx'S : x' ∈ S := by simp [S]
  have hyS : y ∈ S := by simp [S]
  have hy'S : y' ∈ S := by simp [S]
  have hoff : ∀ b b' : Site d, b ∈ S → b' ∈ S → ∀ z, z ∉ S →
      ((if z = b then 1 else 0) - (if z = b' then 1 else 0) : ℝ) = 0 := by
    intro b b' hb hb' z hz
    have h₁ : z ≠ b := fun h => hz (h ▸ hb)
    have h₂ : z ≠ b' := fun h => hz (h ▸ hb')
    simp only [h₁, h₂, ↓reduceIte, sub_self]
  have hsum : ∀ b b' : Site d, b ∈ S → b' ∈ S → ∀ F : Site d → ℝ,
      ∑ z ∈ S, ((if z = b then 1 else 0) - (if z = b' then 1 else 0)) * F z = F b - F b' := by
    intro b b' hb hb' F
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      hb, hb', ↓reduceIte]
  have hlap : ∀ b b' : Site d, b ∈ infiniteCluster ω → b' ∈ infiniteCluster ω →
      ∀ z ∈ infiniteCluster ω, laplacian ω (fun w => g w b - g w b') z =
        (if z = b then 1 else 0) - (if z = b' then 1 else 0) := by
    intro b b' hb hb' z hz
    rw [laplacian_sub_apply, (hg b hb).1 z hz, (hg b' hb').1 z hz]
  have key := sum_mul_eq_sum_mul_of_tendsto_zero hS (hoff x x' hxS hx'S) (hoff y y' hyS hy'S)
    (hlap x x' hx hx') (hlap y y' hy hy') (hg.tendsto_sub hd hx hx') (hg.tendsto_sub hd hy hy')
  rwa [hsum y y' hyS hy'S, hsum x x' hxS hx'S] at key

end Dipole

/-! ### Symmetry -/

section Symmetry

variable {a C C₁ : ℝ} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-- The infinite cluster is an infinite set as soon as it is nonempty. -/
lemma infinite_infiniteCluster {x : Site d} (hx : x ∈ infiniteCluster ω) :
    (infiniteCluster ω).Infinite := by
  refine Set.Infinite.mono (fun z (hz : (openGraph ω).Reachable x z) => ?_) hx
  have hcl : cluster ω z = cluster ω x := by
    ext w
    exact ⟨fun hw => hz.trans hw, fun hw => hz.symm.trans hw⟩
  change (cluster ω z).Infinite
  rw [hcl]
  exact hx

/-- **Symmetry of the normalized Green function.** In dimension `d ≥ 2`, let `g` be the Green
function of the infinite cluster normalized at infinity by `Γ`, and assume the normalization
also holds in the pole: `g(x, y) - Γ(|x - y|) → 0` as `y → ∞` in the infinite cluster. Then
`g(x, y) = g(y, x)` for all sites `x`, `y` of the infinite cluster.

By reciprocity for dipoles, the skew part `s(x, y) = g(x, y) - g(y, x)` satisfies
`s(x, y) = s(x, z) - s(y, z)` for every `z`, and the right side tends to zero as `z → ∞`. -/
theorem IsNormalizedGreenFunction.symm (hd : 2 ≤ d) (hg : IsNormalizedGreenFunction d a ω g)
    (hpole : ∀ x ∈ infiniteCluster ω, Tendsto (fun y : infiniteCluster ω =>
        g x y - fundamentalSolution d a (dist (toEuclidean x) (toEuclidean (y : Site d))))
      cofinite (𝓝 0))
    {x y : Site d} (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω) :
    g x y = g y x := by
  -- The skew part `s(x, z)` tends to zero as `z → ∞`.
  have hskew : ∀ b ∈ infiniteCluster ω,
      Tendsto (fun z : infiniteCluster ω => g b z - g z b) cofinite (𝓝 0) := by
    intro b hb
    have h := (hpole b hb).sub (hg b hb).2
    rw [sub_zero] at h
    refine h.congr fun z => ?_
    rw [dist_comm (toEuclidean (z : Site d))]
    ring
  have := (infinite_infiniteCluster hx).to_subtype
  have hconst : ∀ z : infiniteCluster ω,
      g x y - g y x = (g x z - g z x) - (g y z - g z y) := by
    intro z
    have := hg.dipole_symm hd hx hy hy z.2
    linarith
  have hlim := (hskew x hx).sub (hskew y hy)
  rw [sub_zero] at hlim
  exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr hconst) hlim)

/-- Under the bound `(dg)`, `g(x, y) - Γ(|x - y|) → 0` as the pole `y` goes to infinity in the
infinite cluster, provided the thresholds are eventually below the distance to `x`. -/
theorem HasGreenAsymptotics.tendsto_pole (hd : 2 ≤ d) (h : HasGreenAsymptotics d a C ω g T)
    {x : Site d} (hx : x ∈ infiniteCluster ω)
    (hT : ∀ᶠ y : Site d in cofinite, T y ≤ dist (toEuclidean x) (toEuclidean y)) :
    Tendsto (fun y : infiniteCluster ω =>
        g x y - fundamentalSolution d a (dist (toEuclidean x) (toEuclidean (y : Site d))))
      cofinite (𝓝 0) := by
  have hdist : Tendsto (fun y : infiniteCluster ω =>
      dist (toEuclidean x) (toEuclidean (y : Site d))) cofinite atTop :=
    (tendsto_dist_cofinite ω x).congr fun y => dist_comm _ _
  have hexp : (0 : ℝ) < (d : ℝ) - 3 / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlim := ((tendsto_rpow_neg_atTop hexp).comp hdist).const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hdist.eventually_ge_atTop 1,
    Subtype.val_injective.tendsto_cofinite.eventually hT] with y hy₁ hyT
  have hxy : x ≠ (y : Site d) := by
    rintro hxy
    rw [hxy, dist_self] at hy₁
    exact absurd hy₁ (by norm_num)
  rw [Real.norm_eq_abs, Function.comp_apply,
    show -((d : ℝ) - 3 / 2) = 2 - (d : ℝ) - 1 / 2 by ring]
  exact h y y.2 x hx hxy hyT

/-- Thresholds that are polylogarithmic in boxes are eventually below the distance to a fixed
site: if, for all large `l`, `T(y) ≤ (log l)^{C₁}` whenever `|y|_∞ ≤ l`, then
`T(y) ≤ |x - y|` for all but finitely many sites `y`. -/
theorem eventually_le_dist_of_le_log_rpow
    (hT : ∀ᶠ l : ℕ in atTop, ∀ y : Site d, (∀ i, (|y i| : ℝ) ≤ l) → T y ≤ Real.log l ^ C₁)
    (x : Site d) : ∀ᶠ y : Site d in cofinite, T y ≤ dist (toEuclidean x) (toEuclidean y) := by
  set c := ‖toEuclidean x‖
  -- `(log l)^{C₁} + c + 1 ≤ l` for all large `l`.
  have hlog : ∀ᶠ l : ℕ in atTop, Real.log l ^ C₁ + c + 1 ≤ l := by
    have h₁ := (isLittleO_log_rpow_rpow_atTop C₁ one_pos).def (c := 1 / 2) (by norm_num)
    have h : ∀ᶠ t : ℝ in atTop, Real.log t ^ C₁ + c + 1 ≤ t := by
      filter_upwards [h₁, eventually_ge_atTop (2 * (c + 1)), eventually_ge_atTop 0]
        with t ht₁ ht₂ ht₀
      rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht₀] at ht₁
      linarith [le_abs_self (Real.log t ^ C₁)]
    exact tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hT.and hlog)
  -- Beyond distance `L` from `x`, the threshold is below the distance.
  refine eventually_cofinite.2 ((finite_setOf_dist_le x L).subset fun y hy => ?_)
  by_contra hfar
  apply hy
  have hfar : (L : ℝ) < dist (toEuclidean y) (toEuclidean x) := not_le.1 hfar
  set r := dist (toEuclidean y) (toEuclidean x)
  have hr : ‖toEuclidean y‖ ≤ r + c := by
    have := norm_sub_norm_le (toEuclidean y) (toEuclidean x)
    rw [← dist_eq_norm] at this
    linarith
  have hc : 0 ≤ r + c := by positivity
  have hl₁ : r + c ≤ ⌈r + c⌉₊ := Nat.le_ceil (r + c)
  have hl₂ : (⌈r + c⌉₊ : ℝ) < r + c + 1 := Nat.ceil_lt_add_one hc
  have hLl : L ≤ ⌈r + c⌉₊ := by
    have : (L : ℝ) ≤ ⌈r + c⌉₊ := by linarith [norm_nonneg (toEuclidean x)]
    exact_mod_cast this
  obtain ⟨hTl, hlogl⟩ := hL _ hLl
  have hbox : ∀ i, (|y i| : ℝ) ≤ ⌈r + c⌉₊ := by
    intro i
    have h := PiLp.norm_apply_le (toEuclidean y) i
    have hyi : (toEuclidean y).ofLp i = (y i : ℝ) := rfl
    rw [hyi, Real.norm_eq_abs] at h
    linarith
  have := hTl y hbox
  rw [dist_comm]
  linarith

/-- **Symmetry under `(dg)`.** In dimension `d ≥ 2`, a normalized Green function satisfying the
bound `(dg)` beyond thresholds that are polylogarithmic in boxes is symmetric on the infinite
cluster. -/
theorem IsNormalizedGreenFunction.symm_of_hasGreenAsymptotics (hd : 2 ≤ d)
    (hg : IsNormalizedGreenFunction d a ω g) (h : HasGreenAsymptotics d a C ω g T)
    (hT : ∀ᶠ l : ℕ in atTop, ∀ y : Site d, (∀ i, (|y i| : ℝ) ≤ l) → T y ≤ Real.log l ^ C₁)
    {x y : Site d} (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω) :
    g x y = g y x :=
  hg.symm hd (fun b hb => h.tendsto_pole hd hb (eventually_le_dist_of_le_log_rpow hT b)) hx hy

/-- **Almost sure symmetry of the normalized Green function.** Given the Green function estimate
of Dario and Gu in dimension `d ≥ 2`, almost surely every Green function of the infinite cluster
normalized at infinity by `Γ` (for the conductivity `a = θκ`) is symmetric on the infinite
cluster. -/
theorem ae_isNormalizedGreenFunction_symm (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hgreen : GreenFunctionEstimate d p κ) :
    ∀ᵐ ω ∂(percolation d p), ∀ g : Site d → Site d → ℝ,
      IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g →
        ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x := by
  obtain ⟨C, C₁, -, -, hae⟩ := ae_hasGreenAsymptotics hd hgreen
  filter_upwards [hae] with ω hω g hg x hx y hy
  obtain ⟨T, -, hpoly, -, hall⟩ := hω
  refine hg.symm_of_hasGreenAsymptotics (C₁ := C₁) hd (hall g hg)
    ((hpoly 1).mono fun l hl z hz => ?_) hx hy
  exact hl z fun i => by rw [Real.rpow_one]; exact hz i

end Symmetry

end SandpileBall
