import SandpilePercolationBall.LocalDensity.PropTestInputs
import SandpilePercolationBall.LocalDensity.HeavyPathDrop
import SandpilePercolationBall.LocalDensity.StationaryThresholdLocal

/-!
# Regularity in the bands about the cubes

Section 7 of the source uses regularity at scale `D` about a centre `o'` through two properties,
for every `z ∈ Q_{D²}(o')` and `D ≤ r ≤ 2 D`, in the band of sup radii `r ± ⌊D / 8⌋` about `z`
(`RegularityInput`): coordinate lifts have polylogarithmic drops on the open bonds of `V` starting
in the band, and the cut edges of `V ∩ Q_r(z)` are linked by open paths inside the band ("Link
all cut endpoints in the stated neighborhood as for the shells above"). We define the regular
configurations and derive both properties deterministically.

## The regular configurations

Fix the conductivity `a`, the constant `C_g` of `(dg)`, random Green scales `M(y)` and an exponent
`K`, and put `S_D = (log D)^K`. A configuration is *band-regular* at scale `D` about `o'`
(`IsBandRegular`) when a normalized Green function exists and every one satisfies `(dg)` beyond
the thresholds `max (M(y), 1)`, all large cubes are pre-good at every centre, and at every site
`c` of the box `Q_{D² + 3D}(o')` the connectivity threshold is at most `⌊S_D⌋` and every scale
`s ≥ S_D` is good. The regularity event `regBand` is the complement of a measurable hull of the
configurations which are not band-regular.

## Deterministic consequences

* *Lift drops.* At a site `x ∈ V` all of whose scales `s ≥ S` are good, the lift of the
  coordinates exists beyond `T₀ = max (S, T₁)` and is within `d C r^{7/8}` of the identity on
  `V ∩ B_r(x)`, `r = T₀ + 1`. Every coordinate lift differs from it by a constant on `V`, so its
  drop across an open bond at `x` is at most `2 d C r^{7/8} + 1 ≤ C' (S + T₁')`.
* *Linking the cut edges.* The initial site of a cut edge of `V ∩ Q_r(z)` lies on the shell
  `S_r(z)`. If the connectivity thresholds on the lattice shell are at most `P`, two sites of
  `S_r(z)` are joined by an open path within sup distance `2 (P + 1)` of the lattice shell
  (`reachable_shellNeighbourhood_of_mem_shellSites`), hence inside the band of width
  `w ≥ 2 (P + 1)`.

## Main definitions

* `IsBandRegular p a C_g M K D o' ω`: the band-regular configurations.
* `regBand p a C_g M K D o'`: the regularity events.

## Main statements

* `measurableSet_regBand`, `isBandRegular_of_mem_regBand`, `measure_compl_regBand`: the events
  are measurable, consist of band-regular configurations, and fail with the outer probability of
  the configurations which are not band-regular.
* `shellNeighbourhood_subset_cutBand`, `exists_reachable_cutBand`: linking the cut edges.
* `exists_norm_sub_le_of_isGoodScale`: drops of coordinate lifts at a site with good scales.
-/

open MeasureTheory Filter

namespace SandpileBall

variable {d : ℕ}

/-! ### The regular configurations -/

/-- The *band-regular* configurations at scale `D` about `o'`, with exponent `K`, for the
conductivity `a`, the constant `C_g` of `(dg)` and the random Green scales `M(y)`; write
`S_D = (log D)^K`:
* a normalized Green function exists, and every one satisfies `(dg)` with constant `C_g` beyond
  the thresholds `max (M(y), 1)`;
* for every centre, all large cubes are pre-good;
* at every site `c` of `Q_{D² + 3D}(o')`: the connectivity threshold is at most `⌊S_D⌋`, and
  every scale `s ≥ S_D` is good, with the density `θ(p)`, the density constant at radius `10` and
  the thresholds `max (M(y), 1)`. -/
structure IsBandRegular (p : unitInterval) (a Cg : ℝ) (M : Site d → Config d → ℝ) (K D : ℕ)
    (o' : Site d) (ω : Config d) : Prop where
  green : (∃ g, IsNormalizedGreenFunction d a ω g) ∧
    ∀ g, IsNormalizedGreenFunction d a ω g →
      HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1
  preGood : ∀ c : Site d, ∀ᶠ N in atTop, IsPreGoodCube ω c N
  connThreshold_le : ∀ c ∈ latticeCube o' (D ^ 2 + 3 * D),
    connThreshold ω c ≤ ⌊Real.log D ^ K⌋₊
  goodScale : ∀ c ∈ latticeCube o' (D ^ 2 + 3 * D), ∀ s ≥ Real.log D ^ K,
    IsGoodScale ω (percolationProbability d p) (densityConstant d 10)
      (fun y => max (M y ω) 1) c s

/-- The regularity event at scale `D` about `o'`: the complement of a measurable hull of the
configurations which are not band-regular. -/
noncomputable def regBand (p : unitInterval) (a Cg : ℝ) (M : Site d → Config d → ℝ) (K D : ℕ)
    (o' : Site d) : Set (Config d) :=
  (toMeasurable (percolation d p) {ω | ¬ IsBandRegular p a Cg M K D o' ω})ᶜ

variable {p : unitInterval} {a Cg : ℝ} {M : Site d → Config d → ℝ} {K D : ℕ} {o' : Site d}

/-- The regularity events are measurable. -/
theorem measurableSet_regBand : MeasurableSet (regBand p a Cg M K D o') :=
  (measurableSet_toMeasurable _ _).compl

/-- The regularity events consist of band-regular configurations. -/
theorem isBandRegular_of_mem_regBand {ω : Config d} (h : ω ∈ regBand p a Cg M K D o') :
    IsBandRegular p a Cg M K D o' ω := by
  by_contra hω
  exact h (subset_toMeasurable _ _ hω)

/-- The regularity events fail with the outer probability of the configurations which are not
band-regular. -/
theorem measure_compl_regBand :
    percolation d p (regBand p a Cg M K D o')ᶜ =
      percolation d p {ω | ¬ IsBandRegular p a Cg M K D o' ω} := by
  rw [regBand, compl_compl, measure_toMeasurable]

/-! ### Boxes and bands -/

/-- The band of sup radii `r ± w` about `z` lies in `Q_{r + w}(z)`. -/
theorem cutBand_subset_latticeCube (z : Site d) (r w : ℕ) :
    cutBand z r w ⊆ latticeCube z (r + w) :=
  fun _ hx => hx.1

/-- The neighbourhood of radius `k ≤ w` of the lattice shell of radius `r` about `z` lies in the
band of sup radii `r ± w` about `z`. -/
theorem shellNeighbourhood_subset_cutBand {z : Site d} {r k w : ℕ} (hk : k ≤ w) :
    shellNeighbourhood z r k ⊆ cutBand z r w := by
  intro y hy
  obtain ⟨c, ⟨-, i, hci⟩, hyc⟩ := id hy
  refine ⟨latticeCube_mono (by omega) (shellNeighbourhood_subset_latticeCube z r k hy), i, ?_⟩
  have h₁ := hyc i
  have hk' : (k : ℤ) ≤ w := by exact_mod_cast hk
  rw [abs_le] at h₁
  rw [le_abs]
  rcases abs_cases (c i - z i) with ⟨h, -⟩ | ⟨h, -⟩
  · left
    rw [h] at hci
    omega
  · right
    rw [h] at hci
    omega

/-- The initial site of a cut edge of `V ∩ Q_r(z)` lies on the shell `S_r(z)`. -/
theorem mem_shellSites_of_mem_cutEdges {ω : Config d} {z : Site d} {r : ℕ}
    {e : Site d × Site d} (he : e ∈ cutEdges ω (cubeSites ω z r)) : e.1 ∈ shellSites ω z r := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_cutEdges_cubeSites.1 he
  obtain ⟨h₁Q, h₁V⟩ := mem_cubeSites.1 h₁
  exact mem_shellSites_of_openAdj (mem_infiniteCluster_of_openAdj h₁V h₃) h₂ h₃.symm h₁Q

/-- A site of the lattice shell of radius `r` about `z`, in dimension `d ≥ 1`. -/
theorem exists_mem_latticeShell (hd : 1 ≤ d) (z : Site d) (r : ℕ) :
    ∃ c, c ∈ latticeShell z r := by
  set i₀ : Fin d := ⟨0, by omega⟩
  refine ⟨Function.update z i₀ (z i₀ + r), fun k => ?_, i₀, ?_⟩
  · by_cases hk : k = i₀
    · subst hk
      rw [Function.update_self, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    · rw [Function.update_of_ne hk, sub_self, abs_zero]
      positivity
  · rw [Function.update_self, add_sub_cancel_left, abs_of_nonneg (by positivity)]

/-- **Linking the cut edges inside the band.** In dimension `d ≥ 2`, assume that at every site
`c` of the lattice shell `{|c - z|_∞ = r}` only finitely many cubes of centre `c` fail to be
pre-good and `T(c) ≤ P`, and let `2 (P + 1) ≤ w`. Then the initial sites of the cut edges of
`V ∩ Q_r(z)` are joined to a common site of `V` by open paths inside the band of sup radii
`r ± w` about `z`. -/
theorem exists_reachable_cutBand (hd : 2 ≤ d) {ω : Config d} {z : Site d} {r P w : ℕ}
    (hPw : 2 * (P + 1) ≤ w)
    (hT : ∀ c ∈ latticeShell z r,
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P) :
    ∃ x₀ ∈ infiniteCluster ω, x₀ ∈ cutBand z r w ∧
      ∀ e ∈ cutEdges ω (cubeSites ω z r), (openGraphIn ω (cutBand z r w)).Reachable x₀ e.1 := by
  have hsub := shellNeighbourhood_subset_cutBand (z := z) (r := r) hPw
  by_cases hne : (cutEdges ω (cubeSites ω z r)).Nonempty
  · -- Link every cut edge to a fixed one through the shell `S_r(z)`.
    obtain ⟨e₀, he₀⟩ := hne
    have hx₀ := mem_shellSites_of_mem_cutEdges he₀
    refine ⟨e₀.1, coe_shellSites_subset ω z r hx₀,
      hsub ⟨e₀.1, mem_latticeShell_of_mem_shellSites hx₀, center_mem_latticeCube _ _⟩,
      fun e he => ?_⟩
    exact (reachable_shellNeighbourhood_of_mem_shellSites hd hT hx₀
      (mem_shellSites_of_mem_cutEdges he)).mono (openGraphIn_mono ω hsub)
  · -- Without cut edges, any site of `V` near the lattice shell will do.
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨c, hc⟩ := exists_mem_latticeShell (by omega) z r
    obtain ⟨v, hvV, hvc⟩ := exists_mem_infiniteCluster_mem_latticeCube_of_connThreshold_le
      (by omega) (hT c hc).1 (hT c hc).2
    refine ⟨v, hvV, hsub ⟨c, hc, latticeCube_mono (by omega) hvc⟩, fun e he => ?_⟩
    rw [hne] at he
    exact absurd he (Finset.notMem_empty e)

/-! ### Drops of coordinate lifts -/

/-- **Drops of coordinate lifts at a site with good scales.** In dimension `d ≥ 2`, with
`a, θ > 0`, there are `C, T₁ ≥ 0`, depending only on `d, a, θ, C₀, C_g`, with the following
property. Let `g` be a normalized Green function satisfying `(dg)` with constant `C_g` beyond
thresholds `T`, and `x` a site of the infinite cluster at which every scale `s ≥ S ≥ 0` is good.
Then every coordinate lift `Φ` satisfies `‖Φ(x) - Φ(y)‖ ≤ C (S + T₁)` across every open bond
`(x, y)`. -/
theorem exists_norm_sub_le_of_isGoodScale (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 0 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (S : ℝ), 0 ≤ S → (∀ s ≥ S, IsGoodScale ω θ C₀ T x s) →
      x ∈ infiniteCluster ω → ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ y, OpenAdj ω x y → ‖Φ x - Φ y‖ ≤ C * (S + T₁) := by
  obtain ⟨C, T₁, hC, hT₁, hlift⟩ := exists_isLift hd ha hθ C₀ Cg 1
  refine ⟨2 * d * C + 1, 2 * T₁, by positivity, by linarith, ?_⟩
  intro ω g T hg hG x S hS hgood hx z Φ hΦ y hxy
  set T₀ := max S T₁ with hT₀
  have hT₀1 : 1 ≤ T₀ := hT₁.trans (le_max_right _ _)
  have hT₀0 : 0 < T₀ := by linarith
  obtain ⟨L, hL⟩ := hlift ω g T hg hG x T₀ (le_max_right _ _)
    fun s hs => hgood s ((le_max_left _ _).trans hs)
  set Φ₀ := coordinateLift (L 1) with hΦ₀
  obtain ⟨c, hc⟩ := hL.exists_eq_add hT₀0 (hL.isCoordinateLift hT₀0) hΦ.of_center
  have hy : y ∈ infiniteCluster ω := mem_infiniteCluster_of_openAdj hx hxy
  have hdist : dist (toEuclidean x) (toEuclidean y) = 1 := hxy.dist_toEuclidean
  set r := T₀ + 1 with hr
  have hxr : x ∈ clusterBall ω x r := mem_clusterBall.2 ⟨hx, by rw [dist_self]; linarith⟩
  have hyr : y ∈ clusterBall ω x r :=
    mem_clusterBall.2 ⟨hy, by rw [dist_comm, hdist]; linarith⟩
  have h₁ := hL.norm_coordinateLift_sub_le (by linarith : T₀ ≤ r) hxr
  have h₂ := hL.norm_coordinateLift_sub_le (by linarith : T₀ ≤ r) hyr
  rw [sub_self] at h₁
  have h₃ : Φ x - Φ y =
      (Φ₀ x - 0) - (Φ₀ y - (toEuclidean y - toEuclidean x)) -
        (toEuclidean y - toEuclidean x) := by
    rw [hc x hx, hc y hy]
    abel
  have h₄ : ‖toEuclidean y - toEuclidean x‖ = 1 := by rw [← dist_eq_norm, dist_comm, hdist]
  have hr1 : 1 ≤ r := by linarith
  have h₅ : r ^ (7 / 8 : ℝ) ≤ r :=
    calc r ^ (7 / 8 : ℝ) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      _ = r := Real.rpow_one r
  have hrS : r ≤ S + 2 * T₁ := by
    have := max_le_add_of_nonneg hS (by linarith : (0 : ℝ) ≤ T₁)
    linarith
  have hdC : 0 ≤ (d : ℝ) * C := by positivity
  have h₆ : (d : ℝ) * C * r ^ (7 / 8 : ℝ) ≤ d * C * (S + 2 * T₁) :=
    mul_le_mul_of_nonneg_left (h₅.trans hrS) hdC
  calc ‖Φ x - Φ y‖
      ≤ ‖Φ₀ x - 0‖ + ‖Φ₀ y - (toEuclidean y - toEuclidean x)‖ +
          ‖toEuclidean y - toEuclidean x‖ := by
        rw [h₃]
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ d * C * (S + 2 * T₁) + d * C * (S + 2 * T₁) + 1 := by
        rw [h₄]
        linarith
    _ ≤ (2 * d * C + 1) * (S + 2 * T₁) := by
        have h₇ : (1 : ℝ) ≤ S + 2 * T₁ := by linarith
        have h₈ : (2 * d * C + 1) * (S + 2 * T₁) =
            2 * (d * C * (S + 2 * T₁)) + (S + 2 * T₁) := by ring
        linarith

end SandpileBall
