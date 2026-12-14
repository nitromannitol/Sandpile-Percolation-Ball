import SandpilePercolationBall.LocalDensity.ListGoodMeasSelect
import SandpilePercolationBall.Green.Normalized

/-!
# The normalized Green function is a random variable

If almost surely the infinite cluster `V` has a Green function `g` normalized at infinity by `Γ`
(`IsNormalizedGreenFunction`), then some measurable function `G` of the configuration almost
surely agrees with every normalized Green function on `V × V`
(`exists_measurable_ae_eq_isNormalizedGreenFunction`).

The space `Config d × (ℤ^d → ℤ^d → ℝ)` of pairs of a configuration and a candidate Green
function is a standard Borel space. The pairs `(ω, g)` such that `g` is a normalized Green
function of `ω` form a Borel set (`measurableSet_isNormalizedGreenFunction`): the Laplacian
equations are countably many Borel conditions, and the convergence to zero at infinity along `V`
is equivalent to the countable family of conditions `|h(x)| ≤ (n + 1)⁻¹` for `x ∈ V` with
`|x - y| > N` (`tendsto_subtype_cofinite_zero_iff`), since finite sets of sites are bounded.
Among the normalized Green functions vanishing off `V × V` there is exactly one: setting a
normalized Green function to zero off `V × V` does not change its Laplacian at the sites of `V`,
whose open neighbours lie in `V`, and two normalized Green functions agree on `V × V` by the
maximum principle (`IsNormalizedGreenFunction.eq`). The measurable selection theorem for
uniquely solvable Borel relations (`exists_measurable_forall_mem_of_existsUnique`) concludes.

## Main results

* `tendsto_subtype_cofinite_zero_iff`: pointwise form of convergence to zero at infinity.
* `measurableSet_isNormalizedGreenFunction`: the normalized Green functions form a Borel set.
* `exists_measurable_ae_eq_isNormalizedGreenFunction`: the normalized Green function is almost
  surely equal on `V × V` to a random variable.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Convergence at infinity in pointwise form -/

/-- **Pointwise form of convergence to zero at infinity.** A function tends to zero at infinity
along a set `V` of sites if and only if for every `n` there is `N` such that
`|h(x)| ≤ (n + 1)⁻¹` for every `x ∈ V` at distance more than `N` from a fixed site `y`. -/
theorem tendsto_subtype_cofinite_zero_iff {V : Set (Site d)} {h : Site d → ℝ} (y : Site d) :
    Tendsto (fun x : V => h x) cofinite (𝓝 0) ↔
      ∀ n : ℕ, ∃ N : ℕ, ∀ x ∈ V, (N : ℝ) < dist (toEuclidean x) (toEuclidean y) →
        |h x| ≤ ((n : ℝ) + 1)⁻¹ := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro H n
    have hev := H _ (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
    rw [eventually_cofinite] at hev
    obtain ⟨M, hM⟩ :=
      (hev.image fun x : V => dist (toEuclidean (x : Site d)) (toEuclidean y)).bddAbove
    refine ⟨⌈M⌉₊, fun x hx hxN => ?_⟩
    by_contra hlt
    have hmem : (⟨x, hx⟩ : V) ∈ {x : V | ¬dist (h x) 0 < ((n : ℝ) + 1)⁻¹} := by
      rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
      exact fun h' => hlt h'.le
    have h₁ := hM ⟨_, hmem, rfl⟩
    have h₂ := Nat.le_ceil M
    dsimp only at h₁
    linarith
  · intro H ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := H n
    rw [eventually_cofinite]
    refine ((finite_setOf_dist_le y N).preimage Subtype.val_injective.injOn).subset ?_
    intro x hx
    by_contra hxN
    rw [Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hxN
    refine hx ?_
    rw [Real.dist_eq, sub_zero]
    calc |h x| ≤ ((n : ℝ) + 1)⁻¹ := hN x x.2 hxN
      _ < ε := by
          rw [← one_div]
          exact hn

/-- A normalized Green function in pointwise form. -/
theorem isNormalizedGreenFunction_iff {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} :
    IsNormalizedGreenFunction d a ω g ↔ ∀ y, y ∈ infiniteCluster ω →
      (∀ x, x ∈ infiniteCluster ω →
        laplacian ω (fun z => g z y) x = if x = y then 1 else 0) ∧
      ∀ n : ℕ, ∃ N : ℕ, ∀ x, x ∈ infiniteCluster ω →
        (N : ℝ) < dist (toEuclidean x) (toEuclidean y) →
          |g x y - fundamentalSolution d a (dist (toEuclidean x) (toEuclidean y))| ≤
            ((n : ℝ) + 1)⁻¹ :=
  forall₂_congr fun y _ => and_congr_right' (tendsto_subtype_cofinite_zero_iff
    (h := fun x => g x y - fundamentalSolution d a (dist (toEuclidean x) (toEuclidean y))) y)

/-! ### The Borel set of normalized Green functions -/

/-- Membership of a site in the infinite cluster is measurable in the configuration. -/
private lemma measurable_mem_infiniteCluster_fst' (x : Site d) :
    Measurable fun q : Config d × (Site d → Site d → ℝ) => x ∈ infiniteCluster q.1 :=
  (measurableSet_setOfPred.1 (measurableSet_mem_infiniteCluster x)).comp measurable_fst

/-- Evaluation of the kernel at a pair of sites is measurable. -/
private lemma measurable_snd_apply_apply (x y : Site d) :
    Measurable fun q : Config d × (Site d → Site d → ℝ) => q.2 x y :=
  (measurable_pi_apply y).comp ((measurable_pi_apply x).comp measurable_snd)

/-- The Laplacian in the first variable of the kernel, at a site, is measurable in the
configuration and the kernel. -/
theorem measurable_laplacian_green (x y : Site d) :
    Measurable fun q : Config d × (Site d → Site d → ℝ) => laplacian q.1 (fun z => q.2 z y) x := by
  have hb : ∀ b : Bond d,
      MeasurableSet {q : Config d × (Site d → Site d → ℝ) | q.1 b = true} := fun b => by
    have h : Measurable fun q : Config d × (Site d → Site d → ℝ) => q.1 b :=
      (measurable_pi_apply b).comp measurable_fst
    exact (h.eq_const true).setOf
  unfold laplacian
  refine Finset.measurable_sum _ fun i _ => Measurable.add ?_ ?_
  · exact Measurable.ite (hb _)
      ((measurable_snd_apply_apply _ _).sub (measurable_snd_apply_apply _ _)) measurable_const
  · exact Measurable.ite (hb _)
      ((measurable_snd_apply_apply _ _).sub (measurable_snd_apply_apply _ _)) measurable_const

/-- **The normalized Green functions form a Borel set.** -/
theorem measurableSet_isNormalizedGreenFunction (a : ℝ) :
    MeasurableSet
      {q : Config d × (Site d → Site d → ℝ) | IsNormalizedGreenFunction d a q.1 q.2} := by
  refine measurableSet_setOfPred.2 ?_
  simp only [isNormalizedGreenFunction_iff]
  refine Measurable.forall fun y => (measurable_mem_infiniteCluster_fst' y).imp
    (Measurable.and ?_ ?_)
  · exact Measurable.forall fun x => (measurable_mem_infiniteCluster_fst' x).imp
      ((measurable_laplacian_green x y).eq_const _)
  · refine Measurable.forall fun n => Measurable.exists fun N => Measurable.forall fun x =>
      (measurable_mem_infiniteCluster_fst' x).imp (measurable_const.imp ?_)
    exact measurableSet_setOfPred.1 (measurableSet_le (continuous_abs.measurable.comp
      ((measurable_snd_apply_apply x y).sub measurable_const)) measurable_const)

/-! ### Measurable selection -/

open scoped Classical in
/-- A normalized Green function set to zero off `V × V` is a normalized Green function. -/
theorem IsNormalizedGreenFunction.restrict {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) :
    IsNormalizedGreenFunction d a ω
      fun x y => if x ∈ infiniteCluster ω ∧ y ∈ infiniteCluster ω then g x y else 0 := by
  intro y hy
  obtain ⟨hlap, hlim⟩ := hg y hy
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [← hlap x hx]
    refine laplacian_congr ?_ fun z hz => ?_
    · simp only [hx, hy, and_self, ↓reduceIte]
    · simp only [mem_infiniteCluster_of_openAdj hx hz, hy, and_self, ↓reduceIte]
  · refine hlim.congr fun x => ?_
    simp only [x.2, hy, and_self, ↓reduceIte]

/-- **The normalized Green function is a random variable on the infinite cluster.** If almost
surely a normalized Green function exists, then some measurable function of the configuration
almost surely agrees with every normalized Green function on `V × V`. -/
theorem exists_measurable_ae_eq_isNormalizedGreenFunction {p : unitInterval} {a : ℝ}
    (hg : ∀ᵐ ω ∂percolation d p, ∃ g, IsNormalizedGreenFunction d a ω g) :
    ∃ G : Config d → Site d → Site d → ℝ, Measurable G ∧ ∀ᵐ ω ∂percolation d p,
      ∀ g, IsNormalizedGreenFunction d a ω g →
        ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, G ω x y = g x y := by
  classical
  set μ := percolation d p
  set H : Set (Config d) := {ω | ∃ g, IsNormalizedGreenFunction d a ω g}
  set U : Set (Config d) := (toMeasurable μ Hᶜ)ᶜ
  have hUH : U ⊆ H := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable μ Hᶜ h)
  have hUae : ∀ᵐ ω ∂μ, ω ∈ U := by
    rw [ae_iff]
    change μ Uᶜ = 0
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 hg
  set S : Set (Config d × (Site d → Site d → ℝ)) := {q | IsNormalizedGreenFunction d a q.1 q.2 ∧
    ∀ x y, (x ∉ infiniteCluster q.1 ∨ y ∉ infiniteCluster q.1) → q.2 x y = 0}
  have hSm : MeasurableSet S := by
    refine (measurableSet_isNormalizedGreenFunction a).inter (measurableSet_setOfPred.2 ?_)
    exact Measurable.forall fun x => Measurable.forall fun y =>
      ((measurable_mem_infiniteCluster_fst' x).not.or
        (measurable_mem_infiniteCluster_fst' y).not).imp
        ((measurable_snd_apply_apply x y).eq_const 0)
  have huniq : ∀ ω ∈ U, ∃! g, (ω, g) ∈ S := by
    intro ω hω
    obtain ⟨g, hg⟩ := hUH hω
    refine ⟨fun x y => if x ∈ infiniteCluster ω ∧ y ∈ infiniteCluster ω then g x y else 0,
      ⟨hg.restrict, fun x y hxy => ?_⟩, fun g' hg' => funext fun x => funext fun y => ?_⟩
    · have hn : ¬(x ∈ infiniteCluster ω ∧ y ∈ infiniteCluster ω) := not_and_or.2 hxy
      simp only [hn, ↓reduceIte]
    · by_cases hxy : x ∈ infiniteCluster ω ∧ y ∈ infiniteCluster ω
      · exact hg'.1.eq hg.restrict hxy.1 hxy.2
      · simp only [hxy, ↓reduceIte]
        exact hg'.2 x y (not_and_or.1 hxy)
  obtain ⟨G, hGm, hG⟩ := exists_measurable_forall_mem_of_existsUnique hSm
    (measurableSet_toMeasurable μ Hᶜ).compl huniq
  refine ⟨G, hGm, ?_⟩
  filter_upwards [hUae] with ω hω g hg x hx y hy
  exact (hG ω hω).1.eq hg hx hy

end SandpileBall
