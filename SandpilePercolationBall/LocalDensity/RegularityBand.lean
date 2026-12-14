import SandpilePercolationBall.LocalDensity.PropTestInputs
import SandpilePercolationBall.LocalDensity.HeavyPathDrop
import SandpilePercolationBall.LocalDensity.StationaryThresholdLocal

/-!
# Regularity near the boundaries of the cubes

This file defines the events `regBand` and derives on them the two properties of
`RegularityInput`, for every `z ∈ Q_{D²}(o')` and `D ≤ r ≤ 2 D`, in the band of sup radii
`r ± ⌊D / 8⌋` about `z`: the harmonic coordinates have polylogarithmic drops on the open bonds of
`V` starting in the band, and the bonds leaving `V ∩ Q_r(z)` are joined by open paths inside the
band.
-/

open MeasureTheory Filter

namespace SandpileBall

variable {d : ℕ}

/-! ### The regular configurations -/

/-- The *band-regular* configurations at scale `D` about `o'`, with exponent `K`, for the
conductivity `a`, the constant `C_g` in (2.4) and random minimal scales `M(y)` of the Green
function. With `S_D = (log D)^K`:

* a normalized Green function exists, and every one satisfies (2.4) with constant `C_g` beyond
  the scales `max (M(y), 1)`;
* for every center, all large cubes are pre-good;
* at every point `c` of `Q_{D² + 3D}(o')` the connectivity threshold is at most `⌊S_D⌋`, and
  every scale `s ≥ S_D` is good, with the density `θ(p)`, the density constant at radius `10` and
  the scales `max (M(y), 1)`. -/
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

/-- The neighborhood of radius `k ≤ w` of the lattice shell of radius `r` about `z` lies in the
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

/-- A bond leaving `V ∩ Q_r(z)` starts on the shell `S_r(z)`. -/
theorem mem_shellSites_of_mem_cutEdges {ω : Config d} {z : Site d} {r : ℕ}
    {e : Site d × Site d} (he : e ∈ cutEdges ω (cubeSites ω z r)) : e.1 ∈ shellSites ω z r := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_cutEdges_cubeSites.1 he
  obtain ⟨h₁Q, h₁V⟩ := mem_cubeSites.1 h₁
  exact mem_shellSites_of_openAdj (mem_infiniteCluster_of_openAdj h₁V h₃) h₂ h₃.symm h₁Q

/-- A point of the lattice shell of radius `r` about `z`, in dimension `d ≥ 1`. -/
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

/-- **Joining the exiting bonds inside the band.** In dimension `d ≥ 2`, assume that at every
point `c` of the lattice shell `{|c - z|_∞ = r}` only finitely many cubes of center `c` fail to be
pre-good and `T(c) ≤ P`, and let `2 (P + 1) ≤ w`. Then the initial vertices of the bonds leaving
`V ∩ Q_r(z)` are joined to a common vertex of `V` by open paths inside the band of sup radii
`r ± w` about `z`. -/
theorem exists_reachable_cutBand (hd : 2 ≤ d) {ω : Config d} {z : Site d} {r P w : ℕ}
    (hPw : 2 * (P + 1) ≤ w)
    (hT : ∀ c ∈ latticeShell z r,
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P) :
    ∃ x₀ ∈ infiniteCluster ω, x₀ ∈ cutBand z r w ∧
      ∀ e ∈ cutEdges ω (cubeSites ω z r), (openGraphIn ω (cutBand z r w)).Reachable x₀ e.1 := by
  have hsub := shellNeighbourhood_subset_cutBand (z := z) (r := r) hPw
  by_cases hne : (cutEdges ω (cubeSites ω z r)).Nonempty
  · -- Join every exiting bond to a fixed one through the shell `S_r(z)`.
    obtain ⟨e₀, he₀⟩ := hne
    have hx₀ := mem_shellSites_of_mem_cutEdges he₀
    refine ⟨e₀.1, coe_shellSites_subset ω z r hx₀,
      hsub ⟨e₀.1, mem_latticeShell_of_mem_shellSites hx₀, center_mem_latticeCube _ _⟩,
      fun e he => ?_⟩
    exact (reachable_shellNeighbourhood_of_mem_shellSites hd hT hx₀
      (mem_shellSites_of_mem_cutEdges he)).mono (openGraphIn_mono ω hsub)
  · -- Without exiting bonds, any point of `V` near the lattice shell will do.
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨c, hc⟩ := exists_mem_latticeShell (by omega) z r
    obtain ⟨v, hvV, hvc⟩ := exists_mem_infiniteCluster_mem_latticeCube_of_connThreshold_le
      (by omega) (hT c hc).1 (hT c hc).2
    refine ⟨v, hvV, hsub ⟨c, hc, latticeCube_mono (by omega) hvc⟩, fun e he => ?_⟩
    rw [hne] at he
    exact absurd he (Finset.notMem_empty e)

/-! ### Drops of harmonic coordinates -/

/-- **Drops of harmonic coordinates at a point with good scales.** In dimension `d ≥ 2`, with
`a, θ > 0`, there are `C, T₁ ≥ 0`, depending only on `d, a, θ, C₀, C_g`, with the following
property. Let `g` be a normalized Green function satisfying (2.4) with constant `C_g` beyond
scales `T`, and `x` a vertex of the infinite cluster at which every scale `s ≥ S ≥ 0` is good.
Then all harmonic coordinates `Φ` satisfy `‖Φ(x) - Φ(y)‖ ≤ C (S + T₁)` across every open bond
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
