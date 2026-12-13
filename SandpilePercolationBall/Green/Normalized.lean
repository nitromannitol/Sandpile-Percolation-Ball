import SandpilePercolationBall.Main.Statement
import SandpilePercolationBall.Continuum.ProfileLemmas
import SandpilePercolationBall.Percolation.Laplacian

/-!
# The Green function normalized at infinity

The headline theorem compares the odometer with the Green function `g` of the infinite cluster
normalized at infinity by `Γ` (`IsNormalizedGreenFunction`). This file shows that this object is
well defined:

* `nonpos_of_laplacian_nonpos_of_tendsto_zero`, `nonneg_of_laplacian_nonneg_of_tendsto_zero`:
  the maximum principle on the infinite cluster. A subharmonic function (`laplacian ω h ≤ 0`)
  tending to zero at infinity is nonpositive, and a superharmonic one (`laplacian ω h ≥ 0`) is
  nonnegative. At a maximum, every term `h x - h y` of the Laplacian is nonnegative, so a
  subharmonic function is constant on the open neighbours of a maximum.
* `IsNormalizedGreenFunction.eq`: two normalized Green functions agree on the infinite cluster.
  The difference is harmonic on the infinite cluster and tends to zero at infinity, so it
  vanishes by the maximum principle (`eq_zero_of_harmonic_of_tendsto_zero`).
* `ae_exists_isNormalizedGreenFunction`: given the Green function estimate of Dario and Gu, almost
  surely a normalized Green function exists. In dimension two it is Dario and Gu's Green function
  minus the constant `K(y)`; in higher dimensions it is their Green function.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Open neighbours and clusters -/

lemma cluster_eq_of_openAdj {ω : Config d} {x y : Site d} (hxy : OpenAdj ω x y) :
    cluster ω y = cluster ω x := by
  have hr : (openGraph ω).Reachable x y := SimpleGraph.Adj.reachable hxy
  ext z
  exact ⟨fun hz => hr.trans hz, fun hz => hr.symm.trans hz⟩

/-- An open neighbour of a site of the infinite cluster lies in the infinite cluster. -/
lemma mem_infiniteCluster_of_openAdj {ω : Config d} {x y : Site d}
    (hx : x ∈ infiniteCluster ω) (hxy : OpenAdj ω x y) : y ∈ infiniteCluster ω := by
  change (cluster ω y).Infinite
  rw [cluster_eq_of_openAdj hxy]
  exact hx

/-- If `h` is subharmonic at `x` (`laplacian ω h x ≤ 0`) and no open neighbour of `x` exceeds
`h x`, then every open neighbour has the value `h x`: each term `h x - h y` of the Laplacian is
nonnegative, and their sum is nonpositive. -/
lemma eq_of_openAdj_of_laplacian_nonpos {ω : Config d} {h : Site d → ℝ} {x : Site d}
    (hlap : laplacian ω h x ≤ 0) (hmax : ∀ y, OpenAdj ω x y → h y ≤ h x) :
    ∀ y, OpenAdj ω x y → h y = h x := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ (if ω (x, i) then h x - h (x + unitVec i) else 0) +
        (if ω (x - unitVec i, i) then h x - h (x - unitVec i) else 0) := by
    intro i _
    have h1 : 0 ≤ (if ω (x, i) then h x - h (x + unitVec i) else 0) := by
      split_ifs with hb
      · exact sub_nonneg.2 (hmax _ ⟨i, Or.inl ⟨rfl, hb⟩⟩)
      · exact le_rfl
    have h2 : 0 ≤ (if ω (x - unitVec i, i) then h x - h (x - unitVec i) else 0) := by
      split_ifs with hb
      · exact sub_nonneg.2 (hmax _ ⟨i, Or.inr ⟨by abel, hb⟩⟩)
      · exact le_rfl
    exact add_nonneg h1 h2
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).1
    (le_antisymm hlap (Finset.sum_nonneg hterm))
  intro y ⟨i, hi⟩
  have hi0 := hzero i (Finset.mem_univ i)
  have h1 : 0 ≤ (if ω (x, i) then h x - h (x + unitVec i) else 0) := by
    split_ifs with hb
    · exact sub_nonneg.2 (hmax _ ⟨i, Or.inl ⟨rfl, hb⟩⟩)
    · exact le_rfl
  have h2 : 0 ≤ (if ω (x - unitVec i, i) then h x - h (x - unitVec i) else 0) := by
    split_ifs with hb
    · exact sub_nonneg.2 (hmax _ ⟨i, Or.inr ⟨by abel, hb⟩⟩)
    · exact le_rfl
  rcases hi with ⟨rfl, hb⟩ | ⟨hxy, hb⟩
  · have : (if ω (x, i) then h x - h (x + unitVec i) else 0) = 0 := by linarith
    simp only [hb, ↓reduceIte] at this
    linarith
  · have hy : y = x - unitVec i := by rw [hxy]; abel
    subst hy
    have : (if ω (x - unitVec i, i) then h x - h (x - unitVec i) else 0) = 0 := by linarith
    simp only [hb, ↓reduceIte] at this
    linarith

/-- If `h` is harmonic at `x` and no open neighbour of `x` exceeds `h x`, then every open
neighbour has the value `h x`. -/
lemma eq_of_openAdj_of_laplacian_eq_zero {ω : Config d} {h : Site d → ℝ} {x : Site d}
    (hlap : laplacian ω h x = 0) (hmax : ∀ y, OpenAdj ω x y → h y ≤ h x) :
    ∀ y, OpenAdj ω x y → h y = h x :=
  eq_of_openAdj_of_laplacian_nonpos hlap.le hmax

/-- The sites reachable by open paths from a point of a set closed under open neighbours stay
in the set. -/
lemma mem_of_reachable_of_closed {ω : Config d} {A : Set (Site d)}
    (hA : ∀ x ∈ A, ∀ y, OpenAdj ω x y → y ∈ A) {x y : Site d} (hx : x ∈ A)
    (hxy : (openGraph ω).Reachable x y) : y ∈ A := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hA _ hx _ hadj)

/-- **Maximum principle.** A function subharmonic on the infinite cluster
(`laplacian ω h ≤ 0`) that tends to zero at infinity along the infinite cluster is bounded above
by zero there. -/
lemma nonpos_of_laplacian_nonpos_of_tendsto_zero {ω : Config d} {h : Site d → ℝ}
    (hsub : ∀ x ∈ infiniteCluster ω, laplacian ω h x ≤ 0)
    (hlim : Tendsto (fun x : infiniteCluster ω => h x) cofinite (𝓝 0)) :
    ∀ x ∈ infiniteCluster ω, h x ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀, hpos⟩ := hcon
  set ε := h x₀ / 2 with hε
  have hεpos : 0 < ε := by positivity
  -- The sites of the infinite cluster where `h ≥ ε` form a finite set.
  have hfin : {x : infiniteCluster ω | ε ≤ h x}.Finite := by
    have hev : ∀ᶠ x : infiniteCluster ω in cofinite, h x < ε :=
      hlim.eventually (gt_mem_nhds hεpos)
    rw [eventually_cofinite] at hev
    simpa only [not_lt] using hev
  have hne : (⟨x₀, hx₀⟩ : infiniteCluster ω) ∈ {x : infiniteCluster ω | ε ≤ h x} := by
    change ε ≤ h x₀
    linarith
  obtain ⟨xs, hxs, hxsmax⟩ := hfin.exists_maximalFor (fun x : infiniteCluster ω => h x) _
    ⟨_, hne⟩
  -- `xs` maximizes `h` over the whole infinite cluster.
  have hglob : ∀ y ∈ infiniteCluster ω, h y ≤ h xs := by
    intro y hy
    by_cases hyS : ε ≤ h y
    · by_contra hlt
      push Not at hlt
      have := hxsmax (j := ⟨y, hy⟩) hyS hlt.le
      linarith
    · push Not at hyS
      have : ε ≤ h xs := hxs
      linarith
  -- The level set of the maximum is closed under open neighbours.
  set A : Set (Site d) := {y | y ∈ infiniteCluster ω ∧ h y = h xs} with hAdef
  have hA : ∀ x ∈ A, ∀ y, OpenAdj ω x y → y ∈ A := by
    rintro x ⟨hxV, hxval⟩ y hxy
    have hyV := mem_infiniteCluster_of_openAdj hxV hxy
    refine ⟨hyV, ?_⟩
    have := eq_of_openAdj_of_laplacian_nonpos (hsub x hxV)
      (fun z hz => hxval ▸ hglob z (mem_infiniteCluster_of_openAdj hxV hz)) y hxy
    rw [this, hxval]
  -- The cluster of `xs` lies in `A`, which is finite: a contradiction.
  have hsub : cluster ω xs ⊆ A := fun y hy =>
    mem_of_reachable_of_closed hA ⟨xs.2, rfl⟩ hy
  have hAfin : A.Finite := by
    have : A ⊆ Subtype.val '' {x : infiniteCluster ω | ε ≤ h x} := by
      rintro y ⟨hyV, hyval⟩
      refine ⟨⟨y, hyV⟩, ?_, rfl⟩
      change ε ≤ h y
      rw [hyval]
      exact hxs
    exact (hfin.image _).subset this
  exact xs.2 (hAfin.subset hsub)

/-- **Minimum principle.** A function superharmonic on the infinite cluster
(`laplacian ω h ≥ 0`) that tends to zero at infinity along the infinite cluster is bounded below
by zero there. -/
lemma nonneg_of_laplacian_nonneg_of_tendsto_zero {ω : Config d} {h : Site d → ℝ}
    (hsup : ∀ x ∈ infiniteCluster ω, 0 ≤ laplacian ω h x)
    (hlim : Tendsto (fun x : infiniteCluster ω => h x) cofinite (𝓝 0)) :
    ∀ x ∈ infiniteCluster ω, 0 ≤ h x := by
  intro x hx
  have := nonpos_of_laplacian_nonpos_of_tendsto_zero (h := fun z => -h z)
    (fun z hz => by rw [laplacian_neg_apply, neg_nonpos]; exact hsup z hz)
    (by simpa using hlim.neg) x hx
  exact neg_nonpos.1 this

/-- **Maximum principle.** A function harmonic on the infinite cluster that tends to zero at
infinity along the infinite cluster is bounded above by zero there. -/
lemma nonpos_of_harmonic_of_tendsto_zero {ω : Config d} {h : Site d → ℝ}
    (hharm : ∀ x ∈ infiniteCluster ω, laplacian ω h x = 0)
    (hlim : Tendsto (fun x : infiniteCluster ω => h x) cofinite (𝓝 0)) :
    ∀ x ∈ infiniteCluster ω, h x ≤ 0 :=
  nonpos_of_laplacian_nonpos_of_tendsto_zero (fun x hx => (hharm x hx).le) hlim

/-- **Maximum principle.** A function harmonic on the infinite cluster that tends to zero at
infinity along the infinite cluster vanishes there. -/
theorem eq_zero_of_harmonic_of_tendsto_zero {ω : Config d} {h : Site d → ℝ}
    (hharm : ∀ x ∈ infiniteCluster ω, laplacian ω h x = 0)
    (hlim : Tendsto (fun x : infiniteCluster ω => h x) cofinite (𝓝 0)) :
    ∀ x ∈ infiniteCluster ω, h x = 0 := by
  intro x hx
  exact le_antisymm (nonpos_of_harmonic_of_tendsto_zero hharm hlim x hx)
    (nonneg_of_laplacian_nonneg_of_tendsto_zero (fun z hz => (hharm z hz).ge) hlim x hx)

/-- The normalized Green function is unique on the infinite cluster. -/
theorem IsNormalizedGreenFunction.eq {a : ℝ} {ω : Config d} {g g' : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hg' : IsNormalizedGreenFunction d a ω g')
    {x y : Site d} (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω) :
    g x y = g' x y := by
  obtain ⟨hlap, hlim⟩ := hg y hy
  obtain ⟨hlap', hlim'⟩ := hg' y hy
  have key := eq_zero_of_harmonic_of_tendsto_zero (h := fun z => g z y - g' z y)
    (fun z hz => by rw [laplacian_sub_apply, hlap z hz, hlap' z hz, sub_self])
    (by simpa using hlim.sub hlim') x hx
  exact sub_eq_zero.1 key

/-! ### Existence -/

/-- Only finitely many sites lie within a given distance of a site. -/
lemma finite_setOf_dist_le (y : Site d) (r : ℝ) :
    {x : Site d | dist (toEuclidean x) (toEuclidean y) ≤ r}.Finite := by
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

/-- Along the infinite cluster, the distance to a fixed site tends to infinity. -/
lemma tendsto_dist_cofinite (ω : Config d) (y : Site d) :
    Tendsto (fun x : infiniteCluster ω => dist (toEuclidean (x : Site d)) (toEuclidean y))
      cofinite atTop := by
  refine tendsto_atTop.2 fun r => eventually_cofinite.2 ?_
  refine ((finite_setOf_dist_le y r).preimage Subtype.val_injective.injOn).subset ?_
  intro x hx
  exact (not_le.1 hx).le

/-- Given the Green function estimate of Dario and Gu, almost surely the infinite cluster has a
Green function normalized at infinity by `Γ`, with `a = θκ`. -/
theorem ae_exists_isNormalizedGreenFunction (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hgreen : GreenFunctionEstimate d p κ) :
    ∀ᵐ ω ∂(percolation d p),
      ∃ g : Site d → Site d → ℝ,
        IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g := by
  obtain ⟨C, s, -, -, hy⟩ := hgreen (1 / 2) (by norm_num)
  choose M K _ _ _ hae using hy
  filter_upwards [ae_all_iff.2 hae] with ω hω
  choose! g hg using hω
  refine ⟨fun x y => g y x - (if d = 2 then K y ω else 0), fun y hy => ⟨?_, ?_⟩⟩
  · intro x hx
    rw [laplacian_sub_apply, laplacian_const, sub_zero]
    exact (hg y hy).1.1 x hx
  · obtain ⟨hDG, hK, -⟩ := hg y hy
    have hbridge : ∀ x : infiniteCluster ω,
        fundamentalSolution d (homogenizedConductivity d p κ)
            (dist (toEuclidean (x : Site d)) (toEuclidean y)) =
          homogenizedGreen d p κ (toEuclidean (x : Site d) - toEuclidean y) := by
      intro x
      rw [homogenizedGreen_eq_fundamentalSolution, dist_eq_norm]
    simp only [hbridge]
    by_cases h2 : d = 2
    · have := (hK h2).sub_const (K y ω)
      simp only [sub_self] at this
      refine this.congr fun x => ?_
      simp only [h2, ↓reduceIte]
      ring
    · have hg0 : Tendsto (fun x : infiniteCluster ω => g y x) cofinite (𝓝 0) := by
        have := hDG.2
        simpa only [h2, ↓reduceIte] using this
      have hd3 : (0 : ℝ) < (d : ℝ) - 2 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
        linarith
      have hΓ0 : Tendsto (fun x : infiniteCluster ω =>
          homogenizedGreen d p κ (toEuclidean (x : Site d) - toEuclidean y)) cofinite (𝓝 0) := by
        have hpow := (tendsto_rpow_neg_atTop hd3).comp (tendsto_dist_cofinite ω y)
        have := hpow.const_mul (Real.Gamma ((d : ℝ) / 2 - 1) /
          (2 * Real.pi ^ ((d : ℝ) / 2) * (2 * κ) * percolationProbability d p))
        simp only [mul_zero] at this
        refine this.congr fun x => ?_
        simp only [homogenizedGreen, h2, ↓reduceIte, Function.comp_apply, ← dist_eq_norm,
          neg_sub]
      have := hg0.sub hΓ0
      simp only [sub_zero] at this
      refine this.congr fun x => ?_
      simp only [h2, ↓reduceIte, sub_zero]

end SandpileBall
